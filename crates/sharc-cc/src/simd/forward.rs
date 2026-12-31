// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Forward an in-place map's result into a following unit-stride copy. A
//! forward copy to a higher overlapping address can read its own stores.

use super::emit::{block_copies, exact_trip, used_outside, LoopSite};
use crate::mir::{Addr, Cc, Class, Comp, Imm, MFunc, Op2, Reg, MI};

// TRLC-LINKS: REQ-TC-054, REQ-TC-601
pub(super) fn fuse(mf: &mut MFunc, s: LoopSite) -> Option<u32> {
    let n = exact_trip(mf, s.d, s.cnt)?;
    if !(8..=256).contains(&n) || !n.is_multiple_of(2) || mf.opt_size {
        return None;
    }
    // One or two index initializers between consecutive hardware loops. No
    // alternate entry may need those moves or the unmodified base.
    let moves = s.e + 3;
    let start = moves
        + if matches!(mf.insts.get(moves + 1), Some(MI::Mov(..))) {
            5
        } else {
            4
        };
    for pos in [s.e + 1, start - 3] {
        let [MI::Jump(None, a, false), MI::Label(b)] = *mf.insts.get(pos..pos + 2)? else {
            return None;
        };
        if a != b
            || mf
                .insts
                .iter()
                .enumerate()
                .any(|(i, mi)| i != pos && matches!(mi, MI::Jump(_,label,_) if *label==a))
        {
            return None;
        }
    }
    let [MI::Li(k, Imm::Num(m)), MI::Do(cnt, end)] = *mf.insts.get(start - 1..=start)? else {
        return None;
    };
    if k != cnt || m != n || mf.no_pipeline.contains(&end) {
        return None;
    }
    let stop = start
        + mf.insts[start..]
            .iter()
            .position(|i| matches!(i, MI::LoopEnd(l) if *l==end))?;
    let MI::Jump(None, exit, false) = *mf.insts.get(stop + 1)? else {
        return None;
    };
    let span = &mf.insts[s.d..=stop];
    if mf.names_circ(span) {
        return None;
    }
    let (map, _) = crate::sched::body_ops_pub(mf, s.d, s.e)?;
    let (copy, _) = crate::sched::body_ops_pub(mf, start, stop)?;
    let [MI::Ld(input, false, Addr::Off(base, 0)), MI::Comp(None, Comp::Op2(op @ (Op2::FMul | Op2::FAdd | Op2::FSub), value, l, r)), MI::St(v, false, Addr::Off(w, 0)), MI::Modify(i, j, 1)] =
        *map.as_slice()
    else {
        return None;
    };
    if base != w || i != base || j != base || v != value || (l != input && r != input) {
        return None;
    }
    let [MI::Ld(tmp, false, Addr::Off(src, 0)), MI::St(t, false, Addr::Off(dst, offset)), ref steps @ ..] =
        *copy.as_slice()
    else {
        return None;
    };
    let setup = &mf.insts[moves..start - 3];
    let shared = src == dst;
    let count = if shared { 1 } else { 2 };
    if tmp != t
        || steps.len() != count
        || setup.len() != count
        || !setup.iter().all(|mi| matches!(mi, MI::Mov(None, _, _)))
    {
        return None;
    }
    let init = |reg| {
        if !steps
            .iter()
            .any(|mi| matches!(mi,MI::Modify(p,q,1) if *p==reg && *q==reg))
        {
            return None;
        }
        setup.iter().enumerate().find_map(|(i, mi)| match mi {
            MI::Mov(None, p, x) if *p == reg => Some((moves + i, *x)),
            _ => None,
        })
    };
    let (rewind, from) = init(src)?;
    let (_, to) = init(dst)?;
    if (shared && offset.unsigned_abs() < n) || (!shared && offset != 0) {
        return None;
    }
    let roots = block_copies(mf, s.d);
    let root = |v| roots.get(&v).copied().unwrap_or(v);
    if root(from) != root(base) || mf.class_of(base) != Some(Class::I1) {
        return None;
    }
    // All temporaries must die here. In particular neither copy base nor the
    // invariant can depend on a result or an updated index in the first loop.
    let gain = if l == input { r } else { l };
    let local = [input, value, base, src, dst, tmp, k]
        .into_iter()
        .collect::<std::collections::BTreeSet<_>>();
    if local.len() != 5 + count
        || [from, to, gain, s.cnt].iter().any(|v| local.contains(v))
        || local
            .iter()
            .any(|v| !matches!(v, Reg::V(_)) || mf.is_wide(*v))
        || mf.is_wide(gain)
        || used_outside(mf, &local, (s.d, stop))
    {
        return None;
    }
    let paired = !crate::extmem::leaves(mf, span);
    let fallback = mf.new_label();
    let fast = mf.new_label();
    let out = mf.vreg(Class::I2);
    let mut code = Vec::new();
    let trips = n / if paired { 2 } else { 1 } - 1;
    if shared {
        // Two rows of the same array, separated by at least a full block.
        code.extend([MI::Mov(None, out, base), MI::Modify(out, out, offset)]);
    } else {
        let mut data = |p| {
            let r = root(p);
            if mf.class_of(r) == Some(Class::R) {
                return r;
            }
            let tmp = mf.vreg(Class::R);
            code.push(MI::Mov(None, tmp, p));
            tmp
        };
        let a = data(base);
        let b = data(to);
        let delta = mf.vreg(Class::R);
        // An unsigned difference also admits lower destinations: each store
        // then overwrites only inputs already mapped and forwarded, even in
        // the paired loop. Only a positive short distance needs the fallback.
        code.extend([
            MI::Comp(None, Comp::Op2(Op2::Sub, delta, b, a)),
            MI::Comp(None, Comp::CompU(delta, s.cnt)),
            MI::Jump(Some(Cc::Lt), fallback, false),
            MI::Mov(None, out, to),
        ]);
    }
    let (dm, pm) = if paired {
        code.extend([
            MI::Li(Reg::M(4), Imm::Num(2)),
            MI::Li(Reg::M(12), Imm::Num(2)),
            MI::SimdOn(vec![(gain, gain)], 0),
        ]);
        (Reg::M(4), Reg::M(12))
    } else {
        (Reg::M(6), Reg::M(14))
    };
    // PGR 9-4..9-22: drain the previous output on PM while computing the next
    // result. Peel the first load so neither stream goes past its end.
    let load = MI::Ld(input, false, Addr::Off(base, 0));
    let compute = MI::Comp(None, Comp::Op2(op, value, l, r));
    let write = MI::St(value, false, Addr::Post(base, dm));
    let forward = MI::St(value, true, Addr::Post(out, pm));
    code.extend([
        load.clone(),
        compute.clone(),
        write.clone(),
        MI::Do(Reg::LoopImm(trips as u16), fast),
        load,
        MI::Multi(vec![forward.clone(), compute]),
        write,
        MI::LoopEnd(fast),
        forward,
    ]);
    if paired {
        code.push(MI::SimdOff(0));
    }
    mf.no_pipeline.insert(fast);
    if shared {
        mf.insts.splice(s.d..=stop, code);
    } else {
        code.extend([MI::Jump(None, exit, false), MI::Label(fallback)]);
        // The overlap path can rewind the index instead of keeping a second
        // copy of the base live across both paths (a callee-save on DAG1).
        mf.insts[rewind] = MI::Modify(src, base, -(n as i32));
        mf.no_pipeline.insert(s.end);
        mf.insts.splice(s.d..s.d, code);
    }
    Some(end)
}
