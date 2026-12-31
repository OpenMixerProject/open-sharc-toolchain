// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Address-key analysis, block-local load CSE (`load_cse`), stack-slot type unification, and
//! stack-to-SSA promotion (`mem2reg`, docs/architecture.md).

use super::util::{apply_subst, int_consts, plain_inst, subst};
use crate::ir::*;
use crate::verify::idoms;
use std::collections::{BTreeMap, BTreeSet};

/// Root of an address for [`load_cse`]: a symbol or an SSA value, plus a word offset.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(crate) enum Root {
    Sym(String),
    Val(Value),
}

// TRLC-LINKS: REQ-TC-053
/// Root and constant word offset of every address built by `addr` and `ptradd` with
/// constant offsets (through any number of them), in block order.
pub(super) fn address_keys(
    f: &Function,
    consts: &BTreeMap<Value, i64>,
) -> BTreeMap<Value, (Root, i64)> {
    let mut key: BTreeMap<Value, (Root, i64)> = BTreeMap::new();
    for i in f.blocks.iter().flat_map(|b| b.insts.iter()) {
        let Some(r) = i.result else { continue };
        let k = match (i.op, &i.imm) {
            (Opcode::Addr, Imm::Sym(s, o)) => Some((Root::Sym(s.clone()), *o)),
            (Opcode::PtrAdd, _) => consts.get(&i.args[1]).map(|c| {
                let k = key.get(&i.args[0]).cloned();
                let (root, o) = k.unwrap_or((Root::Val(i.args[0]), 0));
                (root, o.wrapping_add(*c))
            }),
            (Opcode::Bitcast, Imm::Int(_)) => key.get(&i.args[0]).cloned(),
            _ => None,
        };
        if let Some(k) = k {
            key.insert(r, k);
        }
    }
    key
}

// TRLC-LINKS: REQ-TC-144
/// Word ranges of indexed pointers ([`crate::span::index_spans`]): `ptradd b, x` with `x`
/// in a known range (a mask `x & m`, a remainder, a clamp through selects, a scaled index)
/// reaches only those offsets of the root of `b`. Ring buffers in a struct
/// (`d->buf[(i - k) & m]`) then provably miss the struct's other fields. Off with
/// `-fno-index-spans` (unless `-fcircbuf`).
pub(super) fn masked_spans(
    f: &Function,
    consts: &BTreeMap<Value, i64>,
    key_of: &dyn Fn(Value) -> (Root, i64),
) -> BTreeMap<Value, (Root, i64, i64)> {
    if f.attrs.no_index_spans && !f.attrs.circbuf {
        return BTreeMap::new();
    }
    crate::span::index_spans(f, consts, key_of)
}

// TRLC-LINKS: REQ-TC-053
/// Whether the access of `wb` words at `b` misses the `wa` words at key `ka`, by `b`'s
/// indexed range ([`masked_spans`]); `None` when `b` is not masked from the same root.
pub(super) fn span_misses(
    spans: &BTreeMap<Value, (Root, i64, i64)>,
    (ka, wa): (&(Root, i64), i64),
    (b, wb): (Value, i64),
) -> Option<bool> {
    let (root, lo, hi) = spans.get(&b)?;
    (*root == ka.0).then(|| ka.1 + wa <= *lo || *hi + wb <= ka.1)
}

// TRLC-LINKS: REQ-TC-204
/// Inlined and unrolled filters expose constant offsets into local coefficient tables.
pub(super) fn fold_coefficients(
    f: &mut Function,
    tables: &BTreeMap<&str, &[InitWord]>,
    min_words: usize,
) -> bool {
    let keys = address_keys(f, &int_consts(f));
    let mut changed = false;
    for i in f.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        if i.op != Opcode::Load || i.ty != Some(Type::F32) || i.flags.vol {
            continue;
        }
        let Some((Root::Sym(name), offset)) = keys.get(&i.args[0]) else {
            continue;
        };
        let Some(InitWord::Word(bits)) = tables
            .get(name.as_str())
            .filter(|v| v.len() >= min_words)
            .and_then(|v| v.get(usize::try_from(*offset).ok()?))
        else {
            continue;
        };
        i.op = Opcode::Const;
        i.args.clear();
        i.imm = Imm::Int(i64::from(*bits));
        changed = true;
    }
    changed
}

/// Known-word state tracked across one block during [`load_cse`].
struct CseBlock<'a> {
    f: &'a Function,
    key: &'a BTreeMap<Value, (Root, i64)>,
    separate: BTreeSet<(Value, Value)>,
    map: &'a mut BTreeMap<Value, Value>,
    known: BTreeMap<(Root, i64), (Type, Value)>,
}

impl CseBlock<'_> {
    // TRLC-LINKS: REQ-TC-143, REQ-TC-214
    /// Resolves `v` to its `(Root, offset)` key.
    fn key_of(&self, v: Value) -> (Root, i64) {
        self.key.get(&v).cloned().unwrap_or((Root::Val(v), 0))
    }

    // TRLC-LINKS: REQ-TC-143, REQ-TC-214
    /// Handles a non-volatile pointer load: reuses a known value or records this load.
    fn on_load(&mut self, i: &Inst) {
        let k = self.key_of(subst(self.map, i.args[0]));
        let t = i.ty.unwrap();
        let res = i.result.unwrap();
        match self.known.get(&k) {
            Some((kt, v)) if *kt == t => {
                self.map.insert(res, *v);
            }
            _ => {
                self.known.insert(k, (t, res));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-143, REQ-TC-214
    /// Handles a non-volatile pointer store: kills overlapping/other-root words and records it.
    fn on_store(&mut self, i: &Inst) {
        let k = self.key_of(subst(self.map, i.args[0]));
        let v = subst(self.map, i.args[1]);
        let t = self.f.values[v.0 as usize];
        let w = t.words() as i64;
        self.known.retain(|kk, (kt, _)| {
            if let ((Root::Val(a), 0), (Root::Val(b), 0)) = (kk, &k) {
                if w == 1 && kt.words() == 1 && self.separate.contains(&(*a, *b)) {
                    return true;
                }
            }
            kk.0 == k.0 && (kk.1 + kt.words() as i64 <= k.1 || k.1 + w <= kk.1)
        });
        self.known.insert(k, (t, v));
    }

    // TRLC-LINKS: REQ-TC-143, REQ-TC-214
    /// Processes one instruction in block order.
    fn step(&mut self, i: &Inst) {
        let is_plain_ptr =
            || !i.flags.vol && matches!(self.f.values[i.args[0].0 as usize], Type::Ptr(_));
        match i.op {
            Opcode::Load if is_plain_ptr() => self.on_load(i),
            Opcode::Store if is_plain_ptr() => self.on_store(i),
            Opcode::Call if i.flags.nomem => {}
            Opcode::Load | Opcode::Store => self.known.clear(),
            o if o.has_side_effects() || i.flags.vol => self.known.clear(),
            _ => {}
        }
    }
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-214
/// A table row often has a separate `base + index * stride` for each field.
/// Number pure index expressions locally, but only share the resulting row pointer.
/// Then `address_keys` sees the same root for all constant field offsets.
fn share_rows(f: &mut Function, consts: &BTreeMap<Value, i64>) {
    let mut replace = BTreeMap::new();
    for b in &f.blocks {
        let row = |i: &Inst| i.op == Opcode::PtrAdd && !consts.contains_key(&i.args[1]);
        if b.insts.iter().filter(|i| row(i)).nth(1).is_none() {
            continue;
        }
        let mut known = BTreeMap::new();
        let mut number = BTreeMap::new();
        for i in &b.insts {
            let integer = matches!(i.ty, Some(Type::I32 | Type::U32))
                && matches!(
                    i.op,
                    Opcode::Const | Opcode::Conv | Opcode::Add | Opcode::Mul
                );
            if !integer && !matches!(i.op, Opcode::Addr | Opcode::PtrAdd) {
                continue;
            }
            let v = i.result.unwrap();
            let args: Vec<_> = i.args.iter().map(|a| *number.get(a).unwrap_or(a)).collect();
            let first = *known
                .entry((i.op, i.ty, &i.imm, i.flags, args))
                .or_insert(v);
            if first != v {
                number.insert(v, first);
                if row(i) {
                    replace.insert(v, first);
                }
            }
        }
    }
    apply_subst(f, &replace);
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-144
/// Cancel a common word index across stores. For `base[i]` and `other[i+d]`
/// the only aliasing distance is `base - other` modulo 2^32. A dominating
/// unsigned `x < d` excludes zero, even when the common index wraps.
fn separate_words(
    f: &Function,
    id: Block,
    key: &BTreeMap<Value, (Root, i64)>,
    addresses: &BTreeMap<(Value, Value), Value>,
) -> BTreeSet<(Value, Value)> {
    let mut out = BTreeSet::new();
    let b = f.block(id);
    if (f.attrs.no_index_spans && !f.attrs.circbuf)
        || addresses.len() < 2
        || !b.insts.iter().any(|i| i.op == Opcode::Store)
    {
        return out;
    }
    let mut ranges = None;
    let mut dom = None;
    let base = |v: Value| key.get(&v).cloned().unwrap_or((Root::Val(v), 0));
    for add in b
        .insts
        .iter()
        .filter(|i| i.op == Opcode::Add && i.ty == Some(Type::U32))
    {
        let sum = add.result.unwrap();
        let (index, delta) = (add.args[0], add.args[1]);
        if !addresses.keys().any(|&(_, i)| i == sum) || !addresses.keys().any(|&(_, i)| i == index)
        {
            continue;
        }
        let (mut lo, hi) = ranges
            .get_or_insert_with(|| crate::span::Ranges::new(f))
            .range(delta)
            .unwrap();
        if lo == 0 {
            let (preds, doms) = dom.get_or_insert_with(|| (f.preds(), idoms(f)));
            for g in &f.blocks {
                let (Term::CondBr(c, yes, no), Some(cmp)) = (&g.term, g.insts.last()) else {
                    continue;
                };
                if cmp.op == Opcode::Cmp
                    && cmp.result == Some(*c)
                    && cmp.imm == Imm::Cond(Cond::Lt)
                    && cmp.args[1] == delta
                    && yes.block != no.block
                    && yes.block != Block(0)
                    && preds[yes.block.0 as usize].len() == 1
                    && crate::verify::dominates(doms, yes.block, id)
                {
                    lo = 1;
                    break;
                }
            }
        }
        for (&(a, i), &p) in addresses {
            if i != index {
                continue;
            }
            let (root, x) = base(a);
            for (&(b, j), &q) in addresses {
                if j != index && j != sum {
                    continue;
                }
                let (other, y) = base(b);
                let distance = x.wrapping_sub(y) as u32 as i64;
                let offsets = if j == index { 0..=0 } else { lo..=hi };
                if root == other && !offsets.contains(&distance) {
                    out.insert((p, q));
                    out.insert((q, p));
                }
            }
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-214
/// Redundant load elimination within a block and across guards: a load from an
/// address that an earlier load of the same type read, or an earlier store wrote, with no possibly-aliasing store, call or
/// volatile access in between, reuses that value. Addresses are compared as root plus
/// constant offset (`addr sym + k`, `ptradd p, const`): one root and different offsets never
/// alias. Different roots may alias unless their indexed words are provably separate.
pub fn load_cse(f: &mut Function) {
    let consts = int_consts(f);
    // The interchange mutation needs separate SSA addresses for loads and
    // stores of the same state word. Sharing their row would mask the bug.
    if !super::inject::on("interchange_group_per_value") {
        share_rows(f, &consts);
    }
    let mut key = address_keys(f, &consts);
    // Repeated a[k] expressions can each have their own conversion to a
    // signed word offset. Group identical base/index pairs before checking
    // which stores through different indices can preserve a load.
    let mut separate = BTreeMap::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        let mut indices = BTreeMap::new();
        let mut addresses = BTreeMap::new();
        for i in &b.insts {
            if i.op == Opcode::Conv && i.ty == Some(Type::I32) && f.ty(i.args[0]) == Type::U32 {
                indices.insert(i.result.unwrap(), i.args[0]);
            } else if i.op == Opcode::PtrAdd && !consts.contains_key(&i.args[1]) {
                let index = *indices.get(&i.args[1]).unwrap_or(&i.args[1]);
                let p = i.result.unwrap();
                let first = addresses.entry((i.args[0], index)).or_insert(p);
                key.insert(p, (Root::Val(*first), 0));
            }
        }
        let id = Block(bi as u32);
        let pairs = separate_words(f, id, &key, &addresses);
        if !pairs.is_empty() {
            separate.insert(id, pairs);
        }
    }
    let mut map: BTreeMap<Value, Value> = BTreeMap::new();
    let preds = f.preds();
    let mut guards = BTreeMap::new();
    for id in f.rpo() {
        let b = f.block(id);
        let mut st = CseBlock {
            f,
            key: &key,
            separate: separate.remove(&id).unwrap_or_default(),
            map: &mut map,
            known: guards.remove(&id).unwrap_or_default(),
        };
        for i in &b.insts {
            st.step(i);
        }
        // In `if (*p < limit) *p += step`, the compare already needs
        // the old value. Carry only its operands, never through a join.
        if let (Term::CondBr(c, yes, no), Some(cmp)) = (&b.term, b.insts.last()) {
            if cmp.op == Opcode::Cmp && cmp.result == Some(*c) {
                st.known.retain(|_, (_, v)| cmp.args.contains(v));
                for t in [yes, no] {
                    if st.known.is_empty() || preds[t.block.0 as usize].len() != 1 {
                        continue;
                    }
                    // Avoid extending live ranges across unrelated work without
                    // profile data. A guarded tap often reloads its index first.
                    if f.attrs.heat.is_some() {
                        guards.insert(t.block, st.known.clone());
                        continue;
                    }
                    let next = f
                        .block(t.block)
                        .insts
                        .iter()
                        .find(|i| i.op != Opcode::PtrAdd);
                    if let Some(load) = next.filter(|i| i.op == Opcode::Load) {
                        let key = st.key_of(load.args[0]);
                        if let Some(&value) = st.known.get(&key) {
                            guards.insert(t.block, BTreeMap::from([(key, value)]));
                        }
                    }
                }
            }
        }
    }
    if f.attrs.heat.is_some() {
        reuse_map_setup(f, &preds, &mut map);
    }
    apply_subst(f, &map);
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// Adjacent vector maps often select two rows with the same index and gain.
/// Keep the common address arithmetic and loads only if every intervening
/// store writes a different object. LoopMem excludes volatile ops and calls.
fn reuse_map_setup(f: &Function, preds: &[Vec<Block>], map: &mut BTreeMap<Value, Value>) {
    use super::promote::{distinct_objects, loop_mem, object_of};
    let headers = f
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| b.insts.iter().any(|i| i.flags.vector_for));
    if headers.clone().count() < 2 {
        return;
    }
    let dom = idoms(f);
    let obj = object_of(f);
    for (h, _) in headers {
        if dom[h].is_none() {
            continue;
        }
        let Some(lp) = loop_mem(f, (&dom, preds), h) else {
            continue;
        };
        if lp.calls || !lp.dedicated || lp.exits.len() != 1 {
            continue;
        }
        let mut before = lp.e;
        for _ in 0..4 {
            if !f.blocks[before].insts.iter().all(|i| i.op == Opcode::Const) {
                break;
            }
            let [p] = preds[before][..] else { break };
            if !matches!(f.block(p).term, Term::Br(_)) {
                break;
            }
            before = p.0 as usize;
        }
        let mut after = *lp.exits.first().unwrap();
        for _ in 0..4 {
            if !f.blocks[after].insts.is_empty() {
                break;
            }
            let Term::Br(t) = &f.blocks[after].term else {
                break;
            };
            if preds[t.block.0 as usize].len() != 1 {
                break;
            }
            after = t.block.0 as usize;
        }
        if before == after
            || !crate::verify::dominates(&dom, Block(before as u32), Block(after as u32))
        {
            continue;
        }
        let setup = |i: &Inst| match i.op {
            Opcode::Const | Opcode::Addr | Opcode::PtrAdd => true,
            Opcode::Mul => matches!(i.ty, Some(Type::I32 | Type::U32)),
            Opcode::Load => {
                !i.flags.vol
                    && matches!(f.values[i.args[0].0 as usize], Type::Ptr(_))
                    && lp
                        .acc
                        .iter()
                        .all(|&(p, _, store)| !store || distinct_objects(&obj, p, i.args[0]))
            }
            _ => false,
        };
        let first = &f.blocks[before].insts;
        if first.len() > 32 || !first.iter().all(setup) {
            continue;
        }
        let mut known = Vec::<&Inst>::new();
        for i in first
            .iter()
            .chain(f.blocks[after].insts.iter().take_while(|i| setup(i)))
        {
            let Some(v) = i.result else { break };
            if let Some(prev) = known.iter().find(|p| {
                p.op == i.op
                    && p.ty == i.ty
                    && p.imm == i.imm
                    && p.flags == i.flags
                    && p.args
                        .iter()
                        .map(|&a| subst(map, a))
                        .eq(i.args.iter().map(|&a| subst(map, a)))
            }) {
                map.insert(v, prev.result.unwrap());
            } else {
                known.push(i);
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-204
/// Entry-block stack slots mapped to their word count.
fn entry_stack_slots(f: &Function) -> BTreeMap<Value, u32> {
    f.blocks[0]
        .insts
        .iter()
        .filter_map(|i| match (i.op, i.result, &i.imm) {
            (Opcode::Stack, Some(r), Imm::Int(n)) => Some((r, *n as u32)),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// `p = head - tap; if (p < 0) p += length; ... length ...`.
/// The join needs length on either path. Make that read available to the
/// add so if-conversion can remove the wrap branch without speculating a load.
pub(super) fn share_wrap_length(f: &mut Function) {
    let preds = f.preds();
    let keys = address_keys(f, &int_consts(f));
    let mut replace = BTreeMap::new();
    for h in f.rpo() {
        let Term::CondBr(_, yes, no) = &f.block(h).term else {
            continue;
        };
        let (arm, join) = (yes.block, no.block);
        if arm.0 == 0
            || join.0 == 0
            || preds[arm.0 as usize] != [h]
            || preds[join.0 as usize].len() != 2
            || !f.block(arm).params.is_empty()
        {
            continue;
        }
        let Term::Br(end) = &f.block(arm).term else {
            continue;
        };
        let [offset, addr, load, add] = f.block(arm).insts.as_slice() else {
            continue;
        };
        if end.block != join
            || offset.op != Opcode::Const
            || addr.op != Opcode::PtrAdd
            || load.op != Opcode::Load
            || load.flags.vol
            || load.ty != Some(Type::I32)
            || addr.result != Some(load.args[0])
            || add.op != Opcode::Add
            || !add.args.contains(&load.result.unwrap())
        {
            continue;
        }
        let Some(key) = keys.get(&load.args[0]) else {
            continue;
        };
        let Some(next) = f
            .block(join)
            .insts
            .iter()
            .take_while(|i| {
                !i.flags.vol && matches!(i.op, Opcode::Const | Opcode::PtrAdd | Opcode::Load)
            })
            .find(|i| i.op == Opcode::Load && i.ty == load.ty && keys.get(&i.args[0]) == Some(key))
        else {
            continue;
        };
        replace.insert(next.result.unwrap(), load.result.unwrap());
        let lifted: Vec<_> = f.block_mut(arm).insts.drain(..3).collect();
        f.block_mut(h).insts.extend(lifted);
    }
    apply_subst(f, &replace);
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// `x = ready ? line[head] : 0; line[head] = mix(x)` computes the same
/// address twice. Only lift its setup, never the conditional sample load.
/// The empty arm reaches the same store, so even there the setup was required.
pub(super) fn share_guarded_address(f: &mut Function) {
    let preds = f.preds();
    let key = address_keys(f, &int_consts(f));
    let mut replace = BTreeMap::new();
    for h in f.rpo() {
        let Term::CondBr(_, yes, no) = &f.block(h).term else {
            continue;
        };
        let (mut arm, mut skip) = (yes.block, no.block);
        if f.block(arm).insts.is_empty() {
            std::mem::swap(&mut arm, &mut skip);
        }
        let (a, s) = (f.block(arm), f.block(skip));
        let (Term::Br(t), Term::Br(u)) = (&a.term, &s.term) else {
            continue;
        };
        if !s.insts.is_empty()
            || !a.params.is_empty()
            || t.block != u.block
            || [arm, skip]
                .iter()
                .any(|b| b.0 == 0 || preds[b.0 as usize] != [h])
            || t.block.0 == 0
            || preds[t.block.0 as usize].len() != 2
        {
            continue;
        }
        let Some((read, setup)) = a.insts.split_last() else {
            continue;
        };
        if read.op != Opcode::Load
            || read.flags.vol
            || setup.last().and_then(|i| i.result) != Some(read.args[0])
            || setup
                .iter()
                .any(|i| i.flags.vol || !matches!(i.op, Opcode::PtrAdd | Opcode::Load))
        {
            continue;
        }
        let join = &f.block(t.block).insts;
        if f.block(h)
            .insts
            .iter()
            .any(|i| i.op == Opcode::Select && i.ty == Some(Type::I32))
        {
            let mut st = CseBlock {
                f,
                key: &key,
                separate: BTreeSet::new(),
                map: &mut replace,
                known: BTreeMap::new(),
            };
            for i in &f.block(h).insts {
                st.step(i);
            }
            let saved = st.known.clone();
            for i in setup {
                st.step(i);
            }
            st.known = saved;
            for i in join
                .iter()
                .take_while(|i| i.op == Opcode::Load && !i.flags.vol)
            {
                st.step(i);
            }
        }
        let Some(stop) = join
            .iter()
            .position(|i| i.flags.vol || i.op.has_side_effects())
        else {
            continue;
        };
        let store = &join[stop];
        if store.op != Opcode::Store || store.flags.vol {
            continue;
        }
        // Match definitions in order, including the exact base and index.
        let mut same = BTreeMap::new();
        let mut pending = setup.iter().peekable();
        for i in &join[..stop] {
            let Some(def) = pending.peek() else { break };
            if (i.op, i.ty, i.flags, &i.imm) == (def.op, def.ty, def.flags, &def.imm)
                && i.args
                    .iter()
                    .map(|v| subst(&same, *v))
                    .eq(def.args.iter().copied())
            {
                same.insert(i.result.unwrap(), def.result.unwrap());
                pending.next();
            }
        }
        if same.get(&store.args[0]) != Some(&read.args[0]) {
            continue;
        }
        replace.extend(same);
        let n = setup.len();
        let lifted = f.block_mut(arm).insts.drain(..n).collect::<Vec<_>>();
        let guard = &mut f.block_mut(h).insts;
        let at = guard.len() - usize::from(guard.last().is_some_and(|i| i.op == Opcode::Cmp));
        guard.splice(at..at, lifted);
    }
    apply_subst(f, &replace);
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// `p->head = next; if (next >= p->limit) p->head = 0` needs one
/// conditional move and one store. Delay the first store only across a
/// nonvolatile read of a different word in the same object.
pub(super) fn fold_store_reset(f: &mut Function) {
    let constants = int_consts(f);
    let keys = address_keys(f, &constants);
    let key = |v| keys.get(&v).cloned().unwrap_or((Root::Val(v), 0));
    for n in 0..f.blocks.len() {
        let b = &f.blocks[n];
        let Term::CondBr(cond, yes, no) = &b.term else {
            continue;
        };
        let [.., store, load, cmp] = b.insts.as_slice() else {
            continue;
        };
        if store.op != Opcode::Store
            || store.flags.vol
            || load.op != Opcode::Load
            || load.flags.vol
            || cmp.op != Opcode::Cmp
            || cmp.result != Some(*cond)
            || cmp.args[0] != store.args[1]
            || Some(cmp.args[1]) != load.result
        {
            continue;
        }
        let ty = f.ty(store.args[1]);
        let arm = f.block(yes.block);
        let Some((reset, setup)) = arm.insts.split_last() else {
            continue;
        };
        if !matches!(ty, Type::I32 | Type::U32)
            || load.ty != Some(ty)
            || !arm.params.is_empty()
            || !matches!(&arm.term, Term::Br(t) if t == no)
            || setup.iter().any(|i| i.op != Opcode::PtrAdd)
            || reset.op != Opcode::Store
            || reset.flags.vol
            || f.ty(reset.args[1]) != ty
            || !constants.contains_key(&reset.args[1])
        {
            continue;
        }
        let head = key(store.args[0]);
        let limit = key(load.args[0]);
        if key(reset.args[0]) != head || head.0 != limit.0 || head.1 as u32 == limit.1 as u32 {
            continue;
        }
        let args = vec![*cond, reset.args[1], store.args[1]];
        let join = no.clone();
        let result = f.new_value(ty);
        let b = &mut f.blocks[n];
        let mut store = b.insts.remove(b.insts.len() - 3);
        b.insts
            .push(plain_inst((Some(result), Some(ty)), Opcode::Select, args));
        store.args[1] = result;
        b.insts.push(store);
        b.term = Term::Br(join);
        b.prob = None;
    }
}

// TRLC-LINKS: REQ-TC-204, REQ-TC-214
/// A loop with a variable index keeps an array in memory even if another
/// block accesses only fixed words. Forward those stores within that block
/// and drop stores overwritten before anyone reads them. A dynamic access
/// through any derived pointer ends the proof for the entire array.
pub(super) fn forward_local_words(f: &mut Function) {
    let slots = entry_stack_slots(f);
    if !slots.values().any(|n| (2..=16).contains(n)) {
        return;
    }
    let keys = address_keys(f, &int_consts(f));
    let mut map = BTreeMap::new();
    let mut dead = BTreeSet::new();
    for (slot, n) in slots {
        if !(2..=16).contains(&n) {
            continue;
        }
        let Some(may) = crate::noalias::derived(f, slot) else {
            continue;
        };
        for (bi, b) in f.blocks.iter().enumerate() {
            let mut stores = BTreeMap::new();
            for (j, i) in b.insts.iter().enumerate() {
                if i.flags.vol || matches!(i.op, Opcode::Call | Opcode::CallInd | Opcode::Intrin) {
                    stores.clear();
                    continue;
                }
                let Some(ty) = slot_access_ty(f, i, 0) else {
                    continue;
                };
                let addr = i.args[0];
                if !may[addr.0 as usize] {
                    continue;
                }
                let off = match keys.get(&addr) {
                    _ if addr == slot => 0,
                    Some((Root::Val(s), off)) if *s == slot => *off,
                    _ => -1,
                };
                if ty.words() != 1 || !(0..i64::from(n)).contains(&off) {
                    stores.clear();
                } else if i.op == Opcode::Store {
                    if let Some((prev, _)) = stores.insert(off, (j, i.args[1])) {
                        dead.insert((bi, prev));
                    }
                } else if let Some(&(_, value)) = stores.get(&off) {
                    if f.ty(value) == ty {
                        map.insert(i.result.unwrap(), value);
                        dead.insert((bi, j));
                    } else {
                        stores.remove(&off);
                    }
                }
            }
        }
    }
    apply_subst(f, &map);
    for (bi, b) in f.blocks.iter_mut().enumerate() {
        let mut j = 0;
        b.insts.retain(|_| {
            j += 1;
            !dead.contains(&(bi, j - 1))
        });
    }
}

// TRLC-LINKS: REQ-TC-204
/// Returns the access type if operand `k` of `i` is a non-volatile whole-slot load or store.
fn slot_access_ty(f: &Function, i: &Inst, k: usize) -> Option<Type> {
    if i.flags.vol || k != 0 {
        return None;
    }
    match i.op {
        Opcode::Load => i.ty,
        Opcode::Store => Some(f.ty(i.args[1])),
        _ => None,
    }
}

/// Tracking state for finding type-punned stack slots that can unify onto one bitcastable type.
struct UnifyScan {
    words: BTreeMap<Value, u32>,
    ty: BTreeMap<Value, Option<Type>>,
    mixed: BTreeMap<Value, Option<(Type, Block)>>,
    store: BTreeMap<Value, Block>,
}

impl UnifyScan {
    // TRLC-LINKS: REQ-TC-204
    /// Records one operand use of `a` with access type `t` against `words`.
    fn record(&mut self, a: Value, t: Option<Type>, load: bool, at: Block, dom: &[Option<Block>]) {
        let Some(&w) = self.words.get(&a) else {
            return;
        };
        if !load && !self.ty.contains_key(&a) {
            self.store.insert(a, at);
        } else if !load {
            self.store.remove(&a);
        }
        let e = self.ty.entry(a).or_insert(t);
        let (Some(t), Some(s)) = (t, *e) else {
            *e = None;
            return;
        };
        if t.words() != w || (t != s && !crate::verify::bitcast_ok(t, s)) {
            *e = None;
        } else if let Some(read) = self.mixed.get_mut(&a) {
            let Some((ty, first)) = *read else { return };
            if !load || t != ty || !share_cast(dom, self.store[&a], first, at) {
                *read = None;
            }
        } else if t != s {
            // Do not extend a coefficient's live range across independent loops
            // or move casts to multiple reaching stores.
            self.mixed
                .insert(a, (load && self.store.contains_key(&a)).then_some((t, at)));
        }
    }

    // TRLC-LINKS: REQ-TC-204
    /// Extracts slots that had mixed, compatible bitcastable accesses.
    fn targets(self) -> BTreeMap<Value, Type> {
        self.mixed
            .iter()
            .filter_map(|(s, read)| self.ty[s].map(|t| (*s, read.map_or(t, |r| r.0))))
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-204
/// Share within a dominated region or across different dominator subtrees
/// rooted at the copy. Keep casts local to successive sibling loops.
fn share_cast(dom: &[Option<Block>], store: Block, mut first: Block, other: Block) -> bool {
    if crate::verify::dominates(dom, first, other) {
        return true;
    }
    while let Some(parent) = dom[first.0 as usize] {
        if parent == store {
            return !crate::verify::dominates(dom, first, other);
        }
        first = parent;
    }
    false
}

// TRLC-LINKS: REQ-TC-204
/// Type punning through a local (`union { float f; unsigned u; }`, `*(unsigned *)&x`): an
/// entry-block slot accessed only by whole-slot loads and stores of types that bitcast into
/// each other gets one access type; the other accesses go through
/// `bitcast`, so [`mem2reg`] can promote the slot (a bitcast is free in registers).
fn unify_slot_types(f: &mut Function, dom: &[Option<Block>]) {
    let mut scan = UnifyScan {
        words: entry_stack_slots(f),
        ty: BTreeMap::new(),
        mixed: BTreeMap::new(),
        store: BTreeMap::new(),
    };
    for (bi, b) in f.blocks.iter().enumerate() {
        let mut converted = None;
        for i in &b.insts {
            for (k, &a) in i.args.iter().enumerate() {
                scan.record(
                    a,
                    slot_access_ty(f, i, k),
                    i.op == Opcode::Load,
                    Block(bi as u32),
                    dom,
                );
            }
            // Keep the bitcast at the read for a freshly converted float.
            // Casting at the store serializes a register copy behind RND.
            if i.op == Opcode::Store && Some(i.args[1]) == converted {
                scan.store.remove(&i.args[0]);
            }
            converted = i
                .result
                .filter(|_| i.op == Opcode::Conv && i.ty == Some(Type::F32));
        }
    }
    let target = scan.targets();
    if target.is_empty() {
        return;
    }
    for bi in 0..f.blocks.len() {
        rewrite_unified_block(f, bi, &target);
    }
}

// TRLC-LINKS: REQ-TC-204
/// Inserts bitcasts around mismatched-type loads/stores on unified stack slots in block `bi`.
fn rewrite_unified_block(f: &mut Function, bi: usize, target: &BTreeMap<Value, Type>) {
    let mut k = 0;
    while k < f.blocks[bi].insts.len() {
        let i = f.blocks[bi].insts[k].clone();
        let Some(pair) = try_unify_inst(f, &i, target) else {
            k += 1;
            continue;
        };
        f.blocks[bi].insts.splice(k..=k, pair);
        k += 2;
    }
}

// TRLC-LINKS: REQ-TC-204
/// Rewrites a single mismatched-type load or store into a `[load, bitcast]` or `[bitcast, store]`.
fn try_unify_inst(f: &mut Function, i: &Inst, target: &BTreeMap<Value, Type>) -> Option<[Inst; 2]> {
    let st = i.args.first().and_then(|a| target.get(a)).copied()?;
    if i.flags.vol {
        return None;
    }
    match i.op {
        Opcode::Load if i.ty != Some(st) => {
            let t = i.ty?;
            let raw = f.new_value(st);
            let mut ld = i.clone();
            ld.result = Some(raw);
            ld.ty = Some(st);
            let bc = plain_inst((i.result, Some(t)), Opcode::Bitcast, vec![raw]);
            Some([ld, bc])
        }
        Opcode::Store if f.ty(i.args[1]) != st => {
            let v = f.new_value(st);
            let bc = plain_inst((Some(v), Some(st)), Opcode::Bitcast, vec![i.args[1]]);
            let mut stv = i.clone();
            stv.args[1] = v;
            Some([bc, stv])
        }
        _ => None,
    }
}

/// Slot-eligibility state scanned across `f` for [`mem2reg`].
struct SlotScan {
    words: BTreeMap<Value, u32>,
    slot_ty: BTreeMap<Value, Option<Type>>,
    bad: BTreeSet<Value>,
}

impl SlotScan {
    // TRLC-LINKS: REQ-TC-204
    /// Records an instruction operand use of `a` with optional access type `t`.
    fn record_arg(&mut self, a: Value, t: Option<Type>) {
        let Some(e) = self.slot_ty.get_mut(&a) else {
            return;
        };
        let Some(t) = t else {
            self.bad.insert(a);
            return;
        };
        if e.is_some_and(|x| x != t) || t.words() != self.words[&a] {
            self.bad.insert(a);
        }
        *e = Some(t);
    }

    // TRLC-LINKS: REQ-TC-204
    /// Returns the sorted list of promotable `(slot, type)` pairs.
    fn promotable(self) -> Vec<(Value, Type)> {
        let mut v: Vec<(Value, Type)> = self
            .slot_ty
            .iter()
            .filter(|(s, t)| !self.bad.contains(s) && t.is_some())
            .map(|(s, t)| (*s, t.unwrap()))
            .collect();
        v.sort_by_key(|x| x.0);
        v
    }
}

// TRLC-LINKS: REQ-TC-204
/// Finds entry-block stack slots accessed only via non-volatile whole-slot loads and stores.
fn collect_promotable_slots(f: &Function) -> Vec<(Value, Type)> {
    let words = entry_stack_slots(f);
    if words.is_empty() {
        return Vec::new();
    }
    let slot_ty = words.keys().map(|&r| (r, None)).collect();
    let mut scan = SlotScan {
        words,
        slot_ty,
        bad: BTreeSet::new(),
    };
    for b in &f.blocks {
        scan_block_slots(f, b, &mut scan);
    }
    scan.promotable()
}

// TRLC-LINKS: REQ-TC-204
/// Scans one block's instructions and terminator uses for stack-slot eligibility.
fn scan_block_slots(f: &Function, b: &BlockData, scan: &mut SlotScan) {
    for i in &b.insts {
        for (k, &a) in i.args.iter().enumerate() {
            scan.record_arg(a, slot_access_ty(f, i, k));
        }
    }
    for u in b
        .term
        .uses()
        .into_iter()
        .filter(|u| scan.slot_ty.contains_key(u))
    {
        scan.bad.insert(u);
    }
}

// TRLC-LINKS: REQ-TC-204
/// Computes dominance frontiers for all reachable blocks in `f`.
fn dominance_frontiers(
    (idom, preds): (&[Option<Block>], &[Vec<Block>]),
    reachable: &BTreeSet<u32>,
) -> Vec<BTreeSet<u32>> {
    let mut df = vec![BTreeSet::new(); idom.len()];
    for (b, bpreds) in preds.iter().enumerate() {
        if !reachable.contains(&(b as u32)) {
            continue;
        }
        let ps: Vec<Block> = bpreds
            .iter()
            .copied()
            .filter(|p| reachable.contains(&p.0))
            .collect();
        if ps.len() >= 2 {
            add_frontiers_for_join(&mut df, idom, (b, &ps));
        }
    }
    df
}

// TRLC-LINKS: REQ-TC-204
/// Walks up the dominator tree from each predecessor of join block `b`, adding `b` to `df`.
fn add_frontiers_for_join(
    df: &mut [BTreeSet<u32>],
    idom: &[Option<Block>],
    (b, ps): (usize, &[Block]),
) {
    for &p in ps {
        walk_frontier(df, idom, (b, p));
    }
}

// TRLC-LINKS: REQ-TC-204
/// Walks up the dominator chain from predecessor `p` to `idom[b]`, recording `b` in `df`.
fn walk_frontier(df: &mut [BTreeSet<u32>], idom: &[Option<Block>], (b, mut r): (usize, Block)) {
    while Some(r) != idom[b] {
        df[r.0 as usize].insert(b as u32);
        let Some(x) = idom[r.0 as usize] else {
            break;
        };
        r = x;
    }
}

/// Block-parameter placement data built during [`mem2reg`].
struct PhiPlacement {
    phis: BTreeMap<(u32, usize), Value>,
    phi_order: Vec<Vec<usize>>,
}

// TRLC-LINKS: REQ-TC-204
/// Places block parameters at iterated dominance frontiers for all promotable `slots`.
fn place_phis(f: &mut Function, slots: &[(Value, Type)], df: &[BTreeSet<u32>]) -> PhiPlacement {
    let mut out = PhiPlacement {
        phis: BTreeMap::new(),
        phi_order: vec![Vec::new(); f.blocks.len()],
    };
    for (si, &(s, t)) in slots.iter().enumerate() {
        place_slot_phis(f, (si, s, t), (df, &mut out));
    }
    out
}

// TRLC-LINKS: REQ-TC-204
/// Places iterated-dominance-frontier block parameters for one stack slot.
fn place_slot_phis(
    f: &mut Function,
    (si, s, t): (usize, Value, Type),
    (df, out): (&[BTreeSet<u32>], &mut PhiPlacement),
) {
    let mut work: Vec<u32> = f
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| {
            b.insts
                .iter()
                .any(|i| i.op == Opcode::Store && i.args[0] == s)
        })
        .map(|(bi, _)| bi as u32)
        .collect();
    let mut has: BTreeSet<u32> = BTreeSet::new();
    let mut seen: BTreeSet<u32> = work.iter().copied().collect();
    while let Some(x) = work.pop() {
        let targets: Vec<u32> = df[x as usize]
            .iter()
            .copied()
            .filter(|&y| y != 0 && has.insert(y))
            .collect();
        for y in targets {
            let p = f.add_param(Block(y), t);
            out.phis.insert((y, si), p);
            out.phi_order[y as usize].push(si);
            work.extend(seen.insert(y).then_some(y));
        }
    }
}

// TRLC-LINKS: REQ-TC-204
/// Builds initial zero/undef constants at entry for each slot; returns `None` for non-scalar slots.
fn init_undef_consts(f: &mut Function, slots: &[(Value, Type)]) -> Option<(Vec<Value>, Vec<Inst>)> {
    let mut undef = Vec::new();
    let mut consts = Vec::new();
    for &(_, t) in slots {
        let v = f.new_value(t);
        let inst = match t {
            Type::Acc => plain_inst((Some(v), Some(t)), Opcode::AccZero, vec![]),
            Type::Circ(_) | Type::V2(_) => return None,
            _ => Inst {
                result: Some(v),
                ty: Some(t),
                op: Opcode::Const,
                flags: Flags::default(),
                imm: Imm::Int(0),
                args: vec![],
            },
        };
        consts.push(inst);
        undef.push(v);
    }
    Some((undef, consts))
}

// TRLC-LINKS: REQ-TC-204
/// Builds dominator-tree children lists for reachable blocks.
fn dom_children(idom: &[Option<Block>], reachable: &BTreeSet<u32>) -> Vec<Vec<u32>> {
    let mut children = vec![Vec::new(); idom.len()];
    for (b, d) in idom.iter().enumerate().skip(1) {
        if let Some(p) = d.filter(|_| reachable.contains(&(b as u32))) {
            children[p.0 as usize].push(b as u32);
        }
    }
    children
}

/// Shared context for dominator-tree renaming in [`mem2reg`].
struct RenameCtx<'a> {
    pos: &'a BTreeMap<Value, usize>,
    placed: &'a PhiPlacement,
    children: &'a [Vec<u32>],
}

// TRLC-LINKS: REQ-TC-204
/// Renames loads/stores of promoted slots over the dominator tree and returns value replacements.
fn rename_blocks(f: &mut Function, ctx: &RenameCtx, undef: &[Value]) -> BTreeMap<Value, Value> {
    let mut map = BTreeMap::new();
    let mut stack: Vec<(u32, Vec<Value>)> = vec![(0, undef.to_vec())];
    while let Some((b, mut cur)) = stack.pop() {
        rename_one_block(f, ctx, (b, &mut cur, &mut map));
        for &c in ctx.children[b as usize].iter().rev() {
            stack.push((c, cur.clone()));
        }
    }
    map
}

// TRLC-LINKS: REQ-TC-204
/// Rewrites instructions and successor branch arguments for one block during [`mem2reg`] renaming.
fn rename_one_block(
    f: &mut Function,
    ctx: &RenameCtx,
    (b, cur, map): (u32, &mut [Value], &mut BTreeMap<Value, Value>),
) {
    for &si in &ctx.placed.phi_order[b as usize] {
        cur[si] = ctx.placed.phis[&(b, si)];
    }
    let insts = std::mem::take(&mut f.blocks[b as usize].insts);
    let mut kept = Vec::with_capacity(insts.len());
    for i in insts {
        match i.op {
            Opcode::Load if ctx.pos.contains_key(&i.args[0]) => {
                map.insert(i.result.unwrap(), cur[ctx.pos[&i.args[0]]]);
            }
            Opcode::Store if ctx.pos.contains_key(&i.args[0]) => {
                cur[ctx.pos[&i.args[0]]] = i.args[1];
            }
            Opcode::Stack if i.result.is_some_and(|r| ctx.pos.contains_key(&r)) => {}
            _ => kept.push(i),
        }
    }
    f.blocks[b as usize].insts = kept;
    for t in f.blocks[b as usize].term.targets_mut() {
        t.args.extend(
            ctx.placed.phi_order[t.block.0 as usize]
                .iter()
                .map(|&si| cur[si]),
        );
    }
}

// TRLC-LINKS: REQ-TC-204
/// Supplies undefined arguments on branches from unreachable blocks and strips promoted slot uses.
fn patch_unreachable(
    f: &mut Function,
    (reachable, pos): (&BTreeSet<u32>, &BTreeMap<Value, usize>),
    (phi_order, undef): (&[Vec<usize>], &[Value]),
) {
    for (b, blk) in f.blocks.iter_mut().enumerate() {
        if reachable.contains(&(b as u32)) {
            continue;
        }
        for t in blk.term.targets_mut() {
            t.args
                .extend(phi_order[t.block.0 as usize].iter().map(|&si| undef[si]));
        }
        blk.insts
            .retain(|i| !i.args.iter().any(|a| pos.contains_key(a)));
    }
}

// TRLC-LINKS: REQ-TC-204
/// Promotes entry-block stack slots that are only loaded and stored (never escaping, one
/// type, non-volatile) to SSA values with block parameters (Cytron et al., "Efficiently
/// Computing Static Single Assignment Form", 1991).
pub fn mem2reg(f: &mut Function) {
    let idom = idoms(f);
    unify_slot_types(f, &idom);
    let slots = collect_promotable_slots(f);
    if slots.is_empty() {
        return;
    }
    let preds = f.preds();
    let reachable: BTreeSet<u32> = f.rpo().iter().map(|b| b.0).collect();
    let df = dominance_frontiers((&idom, &preds), &reachable);
    let placed = place_phis(f, &slots, &df);
    let Some((undef, mut entry)) = init_undef_consts(f, &slots) else {
        return;
    };
    let pos: BTreeMap<Value, usize> = slots.iter().enumerate().map(|(k, s)| (s.0, k)).collect();
    let children = dom_children(&idom, &reachable);
    let ctx = RenameCtx {
        pos: &pos,
        placed: &placed,
        children: &children,
    };
    let map = rename_blocks(f, &ctx, &undef);
    patch_unreachable(f, (&reachable, &pos), (&placed.phi_order, &undef));
    entry.append(&mut f.blocks[0].insts);
    f.blocks[0].insts = entry;
    apply_subst(f, &map);
}
