// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Exclusive home words (sharc-cc `spillhome`) under the machine-IR check: a spill store to
//! a struct word packed with a PM load through another pointer before it is PROVEN when only
//! accesses at its own address touch the word (in the whole function or in the hardware loop
//! holding the pair), and a COUNTEREXAMPLE without that fact, or for a load outside the loop:
//! the instruction completes its DM access first (PGR 7-20), so the load reads what is stored.
//! With the store first the packed pair is right without any fact.

use sharc_cc::mir::{Addr, MFunc, Reg, MI};
use sharc_cc::spillhome::Exclusive;
use sharc_cc_tv::mir::{check, MirVerdict};

/// How the spill store and the load follow each other.
#[derive(Clone, Copy)]
enum Pair {
    LoadStore,
    StoreLoad,
    Packed,
}

/// `I4 = R4` (the root, defined once), then in a DO loop (with `do_loop`) a spill store of R8
/// to `DM(11, I4)` and a load of R0 through I12 as `pair` says, R0 kept by a store to
/// `DM(12, I4)`.
// TRLC-LINKS: REQ-TC-517
fn func(pair: Pair, do_loop: bool) -> MFunc {
    let st = MI::St(Reg::R(8), false, Addr::Off(Reg::I(4), 11));
    let ld = MI::Ld(Reg::R(0), true, Addr::Off(Reg::I(12), 0));
    let pair = match pair {
        Pair::LoadStore => vec![ld, st],
        Pair::StoreLoad => vec![st, ld],
        Pair::Packed => vec![MI::Multi(vec![st, ld])],
    };
    let mut insts = vec![MI::Mov(None, Reg::I(4), Reg::R(4))];
    if do_loop {
        insts.extend([MI::Mov(None, Reg::R(1), Reg::R(12)), MI::Do(Reg::R(1), 7)]);
    }
    insts.extend(pair);
    insts.push(MI::St(Reg::R(0), false, Addr::Off(Reg::I(4), 12)));
    if do_loop {
        insts.extend([MI::LoopEnd(7), MI::Label(7)]);
    }
    insts.push(MI::Ret);
    MFunc {
        name: "_f".into(),
        insts,
        ..Default::default()
    }
}

/// The check of packing `func`, with the word exclusive in `scope` (none: no fact).
// TRLC-LINKS: REQ-TC-517
fn verdict(scope: Option<Option<u32>>, do_loop: bool) -> MirVerdict {
    let (mut before, mut after) = (func(Pair::LoadStore, do_loop), func(Pair::Packed, do_loop));
    for f in [&mut before, &mut after] {
        f.exclusive = scope
            .map(|scope| Exclusive {
                scope,
                base: Reg::I(4),
                off: 11,
                loads: true,
            })
            .into_iter()
            .collect();
    }
    check(&before, &after, 2)
}

// TRLC-LINKS: REQ-TC-517
#[test]
fn packed_home_store_needs_the_exclusive_word() {
    assert!(matches!(
        verdict(None, false),
        MirVerdict::Counterexample(_)
    ));
    assert!(matches!(verdict(Some(None), false), MirVerdict::Proven));
    assert!(matches!(verdict(Some(Some(7)), true), MirVerdict::Proven));
    // A word exclusive only in another loop proves nothing here.
    assert!(matches!(
        verdict(Some(Some(9)), true),
        MirVerdict::Counterexample(_)
    ));
}

// TRLC-LINKS: REQ-TC-517
#[test]
fn a_store_packed_with_the_load_behind_it_is_proven() {
    let (before, after) = (func(Pair::StoreLoad, false), func(Pair::Packed, false));
    assert!(matches!(check(&before, &after, 2), MirVerdict::Proven));
}
