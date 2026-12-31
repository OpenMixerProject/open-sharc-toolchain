// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Unroll short pointwise maps in groups of four words. One distance check
//! replaces separate versioning for lane pairing and software pipelining.

use super::analyse::analyse;
use super::emit::{block_copies, exact_trip, non_red_defs, used_outside, LoopSite};
use crate::mir::{Addr, Cc, Class, Comp, Imm, MFunc, Op1, Op2, Reg, MI};

// TRLC-LINKS: REQ-TC-054
pub(super) fn unroll(mf: &mut MFunc, s: LoopSite) -> Option<()> {
    let n = exact_trip(mf, s.d, s.cnt)?;
    // Amortise PEYEN and the guard but cap straight-line code at 16 packets.
    if mf.opt_size || !(8..=16).contains(&n) || !n.is_multiple_of(4) {
        return None;
    }
    let MI::Jump(None, exit, false) = *mf.insts.get(s.e + 1)? else {
        return None;
    };
    let (mut body, _) = crate::sched::body_ops_pub(mf, s.d, s.e)?;
    crate::sched::fold_post_modify_pub(mf, &mut body);
    let independent = mf.vector_for.contains(&s.end);
    if independent {
        if let [MI::Ld(x, false, Addr::PostImm(src, 1)), MI::St(y, false, Addr::PostImm(dst, 1))] =
            *body.as_slice()
        {
            if x != y
                || src == dst
                || !super::is_r(mf, x)
                || mf.is_wide(x)
                || used_outside(mf, &std::collections::BTreeSet::from([x]), (s.d, s.e))
            {
                return None;
            }
            let mut code = vec![MI::SimdOn(Vec::new(), 0)];
            for _ in 0..n / 2 {
                let val = mf.vreg(Class::R);
                code.push(MI::Ld(val, false, Addr::PostImm(src, 2)));
                code.push(MI::St(val, false, Addr::PostImm(dst, 2)));
            }
            code.push(MI::SimdOff(0));
            mf.insts.splice(s.d..=s.e, code);
            return Some(());
        }
    }
    let [MI::Ld(input, false, ref a), MI::Comp(None, Comp::Op2(op @ (Op2::FMul | Op2::FAdd | Op2::FSub), value, l, r)), MI::St(v, false, ref b)] =
        *body.as_slice()
    else {
        return None;
    };
    let step = |a: &Addr| match *a {
        Addr::PostImm(p, 1) | Addr::Post(p, Reg::M(6)) => Some(p),
        _ => None,
    };
    let (src, dst) = (step(a)?, step(b)?);
    let info = analyse(mf, &body)?;
    let &[gain] = info.invariants.as_slice() else {
        return None;
    };
    if src == dst
        || v != value
        || (l, r) != (input, gain) && (l, r) != (gain, input)
        || !info.reds.is_empty()
        || [input, gain, value].iter().any(|x| mf.is_wide(*x))
        || used_outside(mf, &non_red_defs(mf, &body, &[]), (s.d, s.e))
    {
        return None;
    }

    let fb = mf.new_label();
    let mut code = Vec::new();
    if !independent {
        let roots = block_copies(mf, s.d);
        let mut data = |p| {
            if let Some(&x) = roots.get(&p).filter(|&&x| super::is_r(mf, x)) {
                return x;
            }
            let x = mf.vreg(Class::R);
            code.push(MI::Mov(None, x, p));
            x
        };
        let (a, b) = (data(src), data(dst));
        let diff = mf.vreg(Class::R);
        let adj = mf.vreg(Class::R);
        let limit = mf.vreg(Class::R);
        // Both loads precede both stores within each group. Only dst-src in
        // 1..=3 can read a stale word. Keep the original loop for those cases.
        code.extend([
            MI::Comp(None, Comp::Op2(Op2::Sub, diff, b, a)),
            MI::Comp(None, Comp::Op1(Op1::Dec, adj, diff)),
            MI::Li(limit, Imm::Num(3)),
            MI::Comp(None, Comp::CompU(adj, limit)),
            MI::Jump(Some(Cc::Lt), fb, false),
        ]);
    }
    code.extend([
        // DAG allocation may move either stream to PM (as for paired loops).
        MI::Li(Reg::M(4), Imm::Num(2)),
        MI::Li(Reg::M(12), Imm::Num(2)),
        MI::SimdOn(vec![(gain, gain)], 0),
    ]);
    // PGR 9-4..9-22: overlap each compute with the other pair's DM move.
    let load = |x| MI::Ld(x, false, Addr::Post(src, Reg::M(4)));
    let store = |x| MI::St(x, false, Addr::Post(dst, Reg::M(4)));
    let compute = |x, y| {
        let (a, b) = if l == input { (x, gain) } else { (gain, x) };
        MI::Comp(None, Comp::Op2(op, y, a, b))
    };
    for _ in 0..n / 4 {
        let [x, y, u, v] = std::array::from_fn(|_| mf.vreg(Class::R));
        code.extend([
            load(x),
            MI::Multi(vec![compute(x, u), load(y)]),
            MI::Multi(vec![compute(y, v), store(u)]),
            store(v),
        ]);
    }
    code.push(MI::SimdOff(0));
    if independent {
        mf.insts.splice(s.d..=s.e, code);
    } else {
        code.extend([MI::Jump(None, exit, false), MI::Label(fb)]);
        mf.guards.push((fb, 2));
        mf.no_pipeline.insert(s.end);
        mf.insts.splice(s.d..s.d, code);
    }
    Some(())
}
