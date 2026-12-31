// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Pointer streams of one global started by two separate `addr` instructions
//! (`busp[i][0]`, `busp[i][1]` read and written through four pointers) merge into one
//! pointer at constant offsets (`sir::opt::merge_pointer_ivs`), so the backend sees lane 1
//! at lane 0's word + 1; the interpreter gives the same memory before and after.

const SRC: &str = r#"
global @bus: dm 8 = [0x3f800000, 0x40000000, 0x40400000, 0x40800000, 0x40a00000, 0x40c00000, 0x40e00000, 0x41000000] export
func @f(i32) export {
bb0(%0: i32):
  %1: i32 = const 0
  %2: i32 = const 2
  %3: i32 = const 1
  %4: ptr.dm = addr @bus
  %5: ptr.dm = addr @bus+1
  %6: ptr.dm = addr @bus
  br bb1(%1, %4, %5, %6)
bb1(%7: i32, %8: ptr.dm, %9: ptr.dm, %10: ptr.dm):
  %11: i1 = cmp.lt %7, %0
  cbr %11, bb2(), bb3()
bb2():
  %12: f32 = load %8
  %13: f32 = load %9
  %14: f32 = add %12, %13
  store %10, %14
  %15: i32 = add %7, %3
  %16: ptr.dm = ptradd %8, %2
  %17: ptr.dm = ptradd %9, %2
  %18: ptr.dm = ptradd %10, %2
  br bb1(%15, %16, %17, %18)
bb3():
  ret
}
"#;

fn run(m: &sir::Module, n: i32) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    it.call("f", &[sir::Val::W(n as u32)]).unwrap();
    it.read_global("bus", 8).unwrap()
}

// TRLC-LINKS: REQ-TC-243
#[test]
fn streams_of_one_global_share_a_pointer() {
    let m = sir::parse_module(SRC).unwrap();
    sir::verify_module(&m).unwrap();
    let mut o = m.clone();
    let f = &mut o.funcs[0];
    sir::opt::merge_pointer_ivs(f);
    sir::opt::remove_dead_params(f);
    sir::verify_module(&o).unwrap();
    assert_eq!(o.funcs[0].blocks[1].params.len(), 2, "{}", o);
    for n in 0..=4 {
        assert_eq!(run(&o, n), run(&m, n), "n = {}", n);
    }
}

// TRLC-LINKS: REQ-TC-243
#[test]
fn private_arrays_share_a_cursor_unless_addresses_are_observed() {
    let src = SRC
        .replace(
            "%4: ptr.dm = addr @bus\n  %5: ptr.dm = addr @bus+1",
            "%4: ptr.dm = stack 8\n  %5: ptr.dm = stack 8",
        )
        .replace(
            "br bb1(%1, %4, %5, %6)",
            "%20: ptr.dm = ptradd %4, %1\n  br bb1(%1, %20, %5, %6)",
        )
        .replace(
            "%12: f32 = load %8",
            "store %8, %7\n  store %9, %0\n  %12: i32 = load %8",
        )
        .replace("%13: f32 = load %9", "%13: i32 = load %9")
        .replace("%14: f32 = add", "%14: i32 = sub");
    for (input, count) in [
        (&src, 3),
        (
            &src.replace(
                "  ret",
                "  %19: i32 = ptrdiff %4, %5\n  store %6, %19\n  ret",
            ),
            4,
        ),
    ] {
        let m = sir::parse_module(input).unwrap();
        sir::verify_module(&m).unwrap();
        let mut o = m.clone();
        sir::opt::merge_pointer_ivs(&mut o.funcs[0]);
        sir::opt::remove_dead_params(&mut o.funcs[0]);
        sir::verify_module(&o).unwrap();
        assert_eq!(o.funcs[0].blocks[1].params.len(), count, "{o}");
        for n in 0..=4 {
            assert_eq!(run(&o, n), run(&m, n));
        }
    }
}

// TRLC-LINKS: REQ-TC-243
#[test]
fn unsigned_index_streams_share_their_constant_start() {
    let src = r#"
global @bus: dm 8 = [1, 2, 3, 4, 11, 12, 13, 14] export
func @f(u32) export {
bb0(%0: u32):
  %1: u32 = const 0
  %2: u32 = const 1
  %3: ptr.dm = addr @bus
  %4: ptr.dm = addr @bus+4
  br bb1(%1)
bb1(%5: u32):
  %6: i1 = cmp.lt %5, %0
  cbr %6, bb2(), bb3()
bb2():
  %7: i32 = conv %5
  %8: ptr.dm = ptradd %3, %7
  %9: i32 = load %8
  %10: ptr.dm = ptradd %4, %7
  %11: i32 = load %10
  %12: i32 = sub %9, %11
  store %8, %12
  %13: u32 = add %5, %2
  br bb1(%13)
bb3():
  ret
}
"#;
    let m = sir::parse_module(src).unwrap();
    let mut o = m.clone();
    sir::opt::optimize(&mut o);
    sir::verify_module(&o).unwrap();
    let f = &o.funcs[0];
    let pointers = f
        .blocks
        .iter()
        .flat_map(|b| &b.params)
        .filter(|&&p| matches!(f.ty(p), sir::Type::Ptr(_)))
        .count();
    assert_eq!(pointers, 1, "{o}");
    for n in 0..=4 {
        assert_eq!(run(&o, n), run(&m, n));
    }
}
