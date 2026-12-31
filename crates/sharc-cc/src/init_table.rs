// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Roll long, straight-line sequences of volatile register updates into a
//! table walk for -Os. Never combine updates, even to the same address.

use sir::build::{Builder, InstHead};
use sir::{Block, Cond, Flags, Imm, Inst, Module, Opcode, Space, Term, Type};

// TRLC-LINKS: REQ-TC-1622
fn constant(i: &Inst, ty: Type) -> Option<u32> {
    match (&i.op, i.ty, &i.imm) {
        (Opcode::Const, Some(t), Imm::Int(n)) if t == ty => Some(*n as u32),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1622
fn update(code: &[Inst]) -> Option<([u32; 3], usize)> {
    let [dst, src, read, mask, and, rest @ ..] = code else {
        return None;
    };
    let ptr = Type::Ptr(Space::Dm);
    let addr = constant(dst, ptr)?;
    if constant(src, ptr)? != addr
        || read.op != Opcode::Load
        || !read.flags.vol
        || read.ty != Some(Type::U32)
        || read.args != [src.result?]
        || and.op != Opcode::And
        || and.args != [read.result?, mask.result?]
    {
        return None;
    }
    let (bits, value, store, n) = match rest {
        [x, or, st, ..] if or.op == Opcode::Or && or.args == [and.result?, x.result?] => {
            (constant(x, Type::U32)?, or.result?, st, 8)
        }
        [st, ..] => (0, and.result?, st, 6),
        _ => return None,
    };
    (store.op == Opcode::Store && store.flags.vol && store.args == [dst.result?, value])
        .then_some(([addr, constant(mask, Type::U32)?, bits], n))
}

// TRLC-LINKS: REQ-TC-1622
pub(super) fn compact(m: &mut Module) {
    for f in &mut m.funcs {
        if !f.attrs.opt_size || f.attrs.interrupt {
            continue;
        }
        // A void return leaves no users of the matched temporary values.
        for idx in 0..f.blocks.len() {
            let block = &f.blocks[idx];
            if block.term != Term::Ret(None) || block.insts.len() < 16 * 6 {
                continue;
            }
            let mut words = Vec::new();
            let mut k = 0;
            let mut start = 0;
            while k < block.insts.len() {
                if let Some((row, n)) = update(&block.insts[k..]) {
                    words.extend(row);
                    k += n;
                } else {
                    words.clear();
                    k += 1;
                    start = k;
                }
            }
            let count = words.len() / 3;
            if count < 16 {
                continue;
            }
            let sym = format!("{}.init.{}", f.name, idx);
            let mut b = Builder {
                func: f.clone(),
                cur: Block(idx as u32),
            };
            b.func.blocks[idx].insts.truncate(start);
            let body = b.block();
            let exit = b.block();
            let base = b.addr(Space::Pm, &sym, 0);
            let n = b.iconst(Type::I32, count as i64);
            b.br(body, &[base, n]);
            b.switch_to(body);
            let p = b.block_param(body, Type::Ptr(Space::Pm));
            let left = b.block_param(body, Type::I32);
            let one = b.iconst(Type::I32, 1);
            let addr = b.load(Type::Ptr(Space::Dm), p);
            let p = b.ptradd(p, one);
            let mask = b.load(Type::U32, p);
            let p = b.ptradd(p, one);
            let bits = b.load(Type::U32, p);
            let next = b.ptradd(p, one);
            let vol = Flags {
                vol: true,
                ..Flags::default()
            };
            let old = b
                .inst(
                    InstHead::new(Opcode::Load, Some(Type::U32)).flags(vol),
                    &[addr],
                )
                .unwrap();
            let masked = b.bin(Opcode::And, old, mask);
            let result = b.bin(Opcode::Or, masked, bits);
            b.inst(
                InstHead::new(Opcode::Store, None).flags(vol),
                &[addr, result],
            );
            let rem = b.bin(Opcode::Sub, left, one);
            let zero = b.iconst(Type::I32, 0);
            let again = b.cmp(Cond::Ne, rem, zero);
            b.cbr(again, (body, &[next, rem]), (exit, &[]));
            b.switch_to(exit);
            b.ret(None);
            *f = b.finish();
            m.globals.push(super::stream_table(crate::cstream::Table {
                sym,
                words,
                pm: true,
            }));
        }
    }
}
