// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Text round trip, verifier rejections, and interpreter programs.

use sir::arith::{self, FMode};
use sir::interp::{run_text, Val};

const FACT: &str = r#"
global @tab: dm 4 = [1, 2, 3, 0x4]
func @fact(i32) -> i32 export {
bb0(%0: i32):
  %1: i32 = const 1
  br bb1(%0, %1)
bb1(%2: i32, %3: i32):
  %4: i32 = const 0
  %5: i1 = cmp.gt %2, %4
  cbr %5, bb2(), bb3()
bb2():
  %6: i32 = mul %3, %2
  %7: i32 = sub %2, %1
  br bb1(%7, %6)
bb3():
  ret %3
}
func @sumtab() -> i32 {
bb0():
  %0: ptr.dm = addr @tab
  %1: i32 = const 0
  %2: i32 = const 4
  br bb1(%0, %1, %1)
bb1(%3: ptr.dm, %4: i32, %5: i32):
  %6: i1 = cmp.lt %5, %2
  cbr %6, bb2(), bb3()
bb2():
  %7: i32 = load %3
  %8: i32 = add %4, %7
  %9: i32 = const 1
  %10: ptr.dm = ptradd %3, %9
  %11: i32 = add %5, %9
  br bb1(%10, %8, %11)
bb3():
  %12: i32 = call @fact(%4)
  ret %12
}
"#;

// TRLC-LINKS: REQ-TC-050
#[test]
fn text_round_trip_and_run() {
    let m = sir::parse_module(FACT).unwrap();
    sir::verify_module(&m).unwrap();
    let printed = m.to_string();
    let m2 = sir::parse_module(&printed).unwrap();
    assert_eq!(m, m2);
    assert_eq!(
        run_text(FACT, "fact", &[Val::i32(5)]).unwrap(),
        Some(Val::i32(120))
    );
    // sum = 10, 10! = 3628800
    assert_eq!(
        run_text(FACT, "sumtab", &[]).unwrap(),
        Some(Val::i32(3628800))
    );
}

// TRLC-LINKS: REQ-TC-450
#[test]
fn verifier_rejects() {
    let bad = [
        // type mismatch
        "func @f(i32, f32) -> i32 {\nbb0(%0: i32, %1: f32):\n  %2: i32 = add %0, %1\n  ret %2\n}\n",
        // use before def in same block
        "func @f() -> i32 {\nbb0():\n  %1: i32 = add %0, %0\n  %0: i32 = const 1\n  ret %1\n}\n",
        // non-dominating use
        "func @f(i1) -> i32 {\nbb0(%0: i1):\n  cbr %0, bb1(), bb2()\nbb1():\n  %1: i32 = const 1\n  br bb2()\nbb2():\n  ret %1\n}\n",
        // sat on float
        "func @f(f32) -> f32 {\nbb0(%0: f32):\n  %1: f32 = add.sat %0, %0\n  ret %1\n}\n",
        // wrong return type
        "func @f(i32) -> f32 {\nbb0(%0: i32):\n  ret %0\n}\n",
        // branch arity
        "func @f(i32) -> i32 {\nbb0(%0: i32):\n  br bb1()\nbb1(%1: i32):\n  ret %1\n}\n",
    ];
    for b in bad {
        let m = sir::parse_module(b).unwrap();
        assert!(sir::verify_module(&m).is_err(), "accepted:\n{}", b);
    }
}

const DSP: &str = r#"
global @buf: dm 5 = [10, 20, 30, 40, 50]
func @fract(q31, q31) -> q31 {
bb0(%0: q31, %1: q31):
  %2: q31 = mul.sat %0, %1
  %3: q31 = add.sat %2, %2
  ret %3
}
func @dot(q31, q31) -> q31 {
bb0(%0: q31, %1: q31):
  %2: acc = acc.zero
  %3: acc = acc.mac.ssf %2, %0, %1
  %4: acc = acc.mac.ssf %3, %0, %1
  %5: acc = acc.sat.ssf %4
  %6: q31 = acc.get.ssf %5
  ret %6
}
func @circ(i32) -> i32 {
bb0(%0: i32):
  %1: ptr.dm = addr @buf
  %2: i32 = const 5
  %3: circ.dm = circ.new %1, %2, %1
  %4: i32 = const 3
  %5: circ.dm = circ.add %3, %4
  %6: circ.dm = circ.add %5, %4
  %7: ptr.dm = circ.ptr %6
  %8: i32 = load %7
  ret %8
}
func @simd(f32, f32) -> f32 {
bb0(%0: f32, %1: f32):
  %2: v2f32 = vbuild %0, %1
  %3: v2f32 = mul %2, %2
  %4: f32 = vget.0 %3
  %5: f32 = vget.1 %3
  %6: f32 = add %4, %5
  ret %6
}
"#;

// TRLC-LINKS: REQ-TC-1612
/// A pass that adds a block and forgets its end leaves it open, not promised unreachable.
#[test]
fn a_new_block_is_open() {
    let mut m = sir::parse_module("func @f() {\nbb0():\n  ret\n}\n").unwrap();
    let f = &mut m.funcs[0];
    let new = f.add_block();
    assert_eq!(f.block(new).term, sir::Term::Open);
    f.blocks[0].term = sir::Term::Br(sir::Target {
        block: new,
        args: vec![],
    });
    let e = sir::verify_module(&m).unwrap_err().to_string();
    assert!(
        e.contains("bb1") && e.contains("without a terminator"),
        "{e}"
    );
}

// TRLC-LINKS: REQ-TC-1612
#[test]
fn reachable_open_block_is_refused() {
    let src = "func @f(i1) {
bb0(%0: i1):
  cbr %0, bb1(), bb2()
bb1():
  open
bb2():
  ret
}
";
    let mut m = sir::parse_module(src).unwrap();
    assert_eq!(m.funcs[0].to_string(), src);
    let e = sir::verify_module(&m).unwrap_err().to_string();
    assert!(e.contains("reachable block without a terminator"), "{e}");
    let trap = sir::Interp::new(&m).call("f", &[Val::W(1)]);
    assert_eq!(trap, Err(sir::interp::Trap::Open("f".into())));
    // The same block is fine once nothing branches to it, or once the source promises that
    // control never gets there.
    m.funcs[0].blocks[1].term = sir::Term::Unreachable;
    sir::verify_module(&m).unwrap();
    m.funcs[0].blocks[1].term = sir::Term::Open;
    m.funcs[0].blocks[0].term = sir::Term::Ret(None);
    sir::verify_module(&m).unwrap();
}

// TRLC-LINKS: REQ-TC-050
#[test]
fn dsp_ops() {
    let src = DSP; // 0.75 * 0.75 = 0.5625; doubled saturates.
    let r = run_text(src, "fract", &[Val::W(0x6000_0000), Val::W(0x6000_0000)]).unwrap();
    assert_eq!(r, Some(Val::W(0x7FFF_FFFF)));
    let r = run_text(src, "dot", &[Val::W(0x8000_0000), Val::W(0x8000_0000)]).unwrap();
    assert_eq!(r, Some(Val::W(0x7FFF_FFFF)));
    let r = run_text(src, "dot", &[Val::W(0x2000_0000), Val::W(0x4000_0000)]).unwrap();
    assert_eq!(r, Some(Val::W(0x2000_0000)));
    // index 0 -> 3 -> 6 wraps to 1 -> buf[1] = 20
    assert_eq!(
        run_text(src, "circ", &[Val::i32(0)]).unwrap(),
        Some(Val::i32(20))
    );
    assert_eq!(
        run_text(src, "simd", &[Val::f32(3.0), Val::f32(4.0)]).unwrap(),
        Some(Val::f32(25.0))
    );
}

/// Random normal operands: where the IEEE single result is a normal number, SHARC
/// arithmetic in the ABI mode must agree bit for bit with IEEE round-to-nearest-even.
// TRLC-LINKS: REQ-TC-050
#[test]
fn float_random_vs_ieee() {
    let mut s = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    let m = FMode::ABI;
    let mut checked = 0;
    for _ in 0..200_000 {
        let r = next();
        let a = f32::from_bits(r as u32);
        let b = f32::from_bits((r >> 32) as u32 ^ ((r as u32) & 0x0F80_0000));
        if !a.is_normal() || !b.is_normal() {
            continue;
        }
        checked += check_basic_ops(a, b, m);
        if a > 0.0 {
            let x = arith::f32_to_40(a.to_bits());
            assert_eq!(arith::f40_to_32(arith::fsqrt(x, m)), a.sqrt().to_bits());
        }
    }
    assert!(checked > 100_000);
}

/// Checks `a + b`, `a - b`, `a * b` and `a / b` in mode `m` against IEEE single where the IEEE
/// result is normal; returns how many it checked.
fn check_basic_ops(a: f32, b: f32, m: FMode) -> usize {
    let (x, y) = (arith::f32_to_40(a.to_bits()), arith::f32_to_40(b.to_bits()));
    let ops: [(f32, u64); 4] = [
        (a + b, arith::fadd(x, y, m)),
        (a - b, arith::fsub(x, y, m)),
        (a * b, arith::fmul(x, y, m)),
        (a / b, arith::fdiv(x, y, m)),
    ];
    let normal = ops
        .iter()
        .enumerate()
        .filter(|(_, (want, _))| want.is_normal());
    let mut checked = 0;
    for (k, (want, got)) in normal {
        assert_eq!(
            arith::f40_to_32(*got),
            want.to_bits(),
            "op {k}: {a:e} {b:e}"
        );
        checked += 1;
    }
    checked
}

// TRLC-LINKS: REQ-TC-204
#[test]
fn constant_coefficients_preserve_bits_and_volatile_reads() {
    let mut m = sir::parse_module(
        "global @coeff: dm 2 = [0x3f800000, 0x80000000] const
func @read() -> f32 export {
bb0():
  %0: ptr.dm = addr @coeff
  %1: f32 = load.vol %0
  %2: ptr.dm = addr @coeff+1
  %3: f32 = load %2
  ret %3
}",
    )
    .unwrap();
    sir::opt::optimize(&mut m);
    sir::verify_module(&m).unwrap();
    let mut loads = m.funcs[0].blocks[0]
        .insts
        .iter()
        .filter(|i| i.op == sir::Opcode::Load);
    assert!(loads.next().unwrap().flags.vol);
    assert!(loads.next().is_none());
    assert_eq!(
        sir::Interp::new(&m).call("read", &[]).unwrap(),
        Some(Val::W((-0.0f32).to_bits()))
    );
}

// TRLC-LINKS: REQ-TC-204
#[test]
fn repeated_float_reads_share_the_cast_of_a_copied_word() {
    let mut m = sir::parse_module(
        "func @f(u32) -> f32 export {
bb0(%0: u32):
  %1: ptr.dm = stack 1
  store %1, %0
  %2: f32 = load %1
  %3: f32 = load %1
  %4: f32 = add %2, %3
  ret %4
}",
    )
    .unwrap();
    sir::opt::mem2reg(&mut m.funcs[0]);
    sir::verify_module(&m).unwrap();
    let casts = m.funcs[0].blocks[0]
        .insts
        .iter()
        .filter(|i| i.op == sir::Opcode::Bitcast);
    assert_eq!(casts.count(), 1);
    let result = sir::Interp::new(&m)
        .call("f", &[Val::W((-1.25f32).to_bits())])
        .unwrap();
    assert_eq!(result, Some(Val::W((-2.5f32).to_bits())));
}

// TRLC-LINKS: REQ-TC-206
/// `opt::div_pow2`: division and remainder by constant powers of two, signed and unsigned,
/// equal to the division they replace for edge-case and random dividends.
#[test]
fn division_by_powers_of_two() {
    let xs = pow2_dividends();
    let ops = |ty| (0..32u32).flat_map(move |k| ["div", "rem"].map(move |op| (ty, op, 1u32 << k)));
    for (ty, op, c) in ["i32", "u32"].into_iter().flat_map(ops) {
        check_div_pow2((ty, op), c, &xs);
    }
    for c in [
        0,
        1,
        0x00800000,
        0x7e800000,
        0x7f000000,
        0x7f800000,
        0x7fc00000,
        2048f32.to_bits(),
        (-0.5f32).to_bits(),
        3f32.to_bits(),
    ] {
        check_div_pow2(("f32", "div"), c, &xs);
    }
    check_div_pow2(("f32", "div.fast"), 2048f32.to_bits(), &xs);
}

// TRLC-LINKS: REQ-TC-206
#[test]
fn division_by_shifted_bit() {
    for base in [1u32, 2, 3, 0x80000000] {
        let src = format!(
            "func @f(u32, i32) -> u32 export {{
bb0(%0: u32, %1: i32):
  %2: u32 = const {base}
  %3: u32 = shl %2, %1
  %4: u32 = div %0, %3
  ret %4
}}\n"
        );
        let before = sir::parse_module(&src).unwrap();
        let mut after = before.clone();
        sir::opt::div_pow2(&mut after.funcs[0]);
        sir::verify_module(&after).unwrap();
        let insts = &after.funcs[0].blocks[0].insts;
        assert_eq!(insts.iter().any(|i| i.op == sir::Opcode::Div), base == 3);
        for s in -33i32..=33 {
            let args = [Val::W(0xa1234567), Val::W(s as u32)];
            let run = |m| sir::Interp::new(m).call("f", &args).unwrap();
            assert_eq!(run(&before), run(&after), "{base} << {s}");
        }
    }
}

/// Edge-case and pseudo-random dividends.
fn pow2_dividends() -> Vec<u32> {
    let mut seed = 0x1234_5678u32;
    let mut xs: Vec<u32> = vec![
        0,
        1,
        2,
        3,
        0x7FFF_FFFF,
        0x8000_0000,
        0x8000_0001,
        u32::MAX,
        u32::MAX - 1,
    ];
    for _ in 0..200 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        xs.push(seed);
    }
    xs
}

/// `div_pow2` on `ty_op.1` (`div` or `rem`) of type `ty_op.0` by `c` keeps the result for
/// every dividend of `xs`.
fn check_div_pow2(ty_op: (&str, &str), c: u32, xs: &[u32]) {
    let (ty, op) = ty_op;
    let src = format!(
        "func @f({ty}) -> {ty} export {{\nbb0(%0: {ty}):\n  %1: {ty} = const {c}\n  %2: {ty} = {op} %0, %1\n  ret %2\n}}\n"
    );
    let m0 = sir::parse_module(&src).unwrap();
    let mut m1 = m0.clone();
    sir::opt::div_pow2(&mut m1.funcs[0]);
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    if ty == "f32" {
        let d = f32::from_bits(c);
        let exact = d.is_normal() && d.recip().is_normal() && d as f64 * d.recip() as f64 == 1.0;
        let mul = m1.funcs[0].blocks[0]
            .insts
            .iter()
            .any(|i| i.op == sir::Opcode::Mul);
        assert_eq!(mul, exact && op == "div", "{op} by {d}");
    }
    for &x in xs {
        let a = sir::Interp::new(&m0).call("f", &[Val::W(x)]).unwrap();
        let b = sir::Interp::new(&m1).call("f", &[Val::W(x)]).unwrap();
        assert_eq!(a, b, "{} {} {:#x} by {:#x}", ty, op, x, c);
    }
}

// TRLC-LINKS: REQ-TC-452
/// `opt::rem_counters`: `(i + c) % P` in a counted loop, as a wraparound counter, equal to
/// the remainders it replaces for negative, zero and large operands (both signednesses).
#[test]
fn remainder_counters() {
    for ty in ["i32", "u32"] {
        let m0 = sir::parse_module(&rem_counter_src(ty)).unwrap();
        let mut m1 = m0.clone();
        sir::opt::rem_counters(&mut m1.funcs[0]);
        sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
        assert!(
            m1.funcs[0].blocks.len() > m0.funcs[0].blocks.len(),
            "not transformed:\n{}",
            m1
        );
        for (i0, len, c, p) in rem_counter_cases() {
            let args = [
                Val::W(i0 as u32),
                Val::W(i0.wrapping_add(len) as u32),
                Val::W(c as u32),
                Val::W(p as u32),
            ];
            let a = sir::Interp::new(&m0).call("f", &args).unwrap();
            let b = sir::Interp::new(&m1).call("f", &args).unwrap();
            assert_eq!(a, b, "{} i0={} len={} c={} P={}", ty, i0, len, c, p);
        }
    }
}

/// A counted loop from `%0` to `%1` summing `(i + %2) % %3` (weighted) in type `ty`.
fn rem_counter_src(ty: &str) -> String {
    format!(
        "func @f({ty}, {ty}, {ty}, {ty}) -> {ty} export {{
bb0(%0: {ty}, %1: {ty}, %2: {ty}, %3: {ty}):
  %4: {ty} = const 0
  br bb1(%0, %4)
bb1(%5: {ty}, %6: {ty}):
  %7: i1 = cmp.lt %5, %1
  cbr %7, bb2(), bb3()
bb2():
  %8: {ty} = add %5, %2
  %9: {ty} = rem %8, %3
  %10: {ty} = const 31
  %11: {ty} = mul %6, %10
  %12: {ty} = add %11, %9
  %13: {ty} = const 1
  %14: {ty} = add %5, %13
  br bb1(%14, %12)
bb3():
  ret %6
}}
"
    )
}

/// The (start, length, offset, modulus) operands, start outermost.
fn rem_counter_cases() -> Vec<(i32, i32, i32, i32)> {
    let i0s = [-10i32, -3, -1, 0, 5, i32::MAX - 5, i32::MIN, -2];
    let lens = [0i32, 1, 7, 20];
    let cs = [0i32, 3, -7, i32::MAX, 1];
    let ps = [1i32, 3, 7, 0, -5, 64, i32::MIN, -1, 2];
    let mut v = Vec::new();
    for (i0, len) in i0s.iter().flat_map(|&i0| lens.map(|len| (i0, len))) {
        let cps = cs.iter().flat_map(|&c| ps.map(|p| (c, p)));
        v.extend(cps.map(|(c, p)| (i0, len, c, p)));
    }
    v
}

// TRLC-LINKS: REQ-TC-204
/// Constant folding of `ptradd` on a constant pointer keeps the offset (open question 26:
/// `eval_pure` had no `ptradd` case, so the fold returned the base pointer).
#[test]
fn fold_ptradd_of_constant_pointer() {
    let src = r#"
func @f() -> ptr.dm export {
bb0():
  %0: ptr.dm = const 0x1000
  %1: i32 = const 4
  %2: ptr.dm = ptradd %0, %1
  %3: i32 = const -8
  %4: ptr.dm = ptradd %2, %3
  ret %4
}
"#;
    let m = sir::parse_module(src).unwrap();
    let before = run_text(src, "f", &[]).unwrap();
    assert_eq!(before, Some(Val::W(0x0FFC)));
    let mut o = m.clone();
    sir::opt::optimize(&mut o);
    let after = run_text(&o.to_string(), "f", &[]).unwrap();
    assert_eq!(after, before, "{}", o);
}

/// A global's output section (`__attribute__((section("x")))` in C) survives the text form.
// TRLC-LINKS: REQ-TC-053
/// The sum of two offsets is a constant that the function has, but only behind the address.
#[test]
fn a_sum_of_offsets_is_ahead_of_the_address_that_uses_it() {
    let src = "func @f(ptr.dm) -> i32 export {
bb0(%0: ptr.dm):
  %1: i32 = const 3
  %2: i32 = const 4
  %3: ptr.dm = ptradd %0, %2
  %4: ptr.dm = ptradd %3, %1
  store %4, %1
  %5: i32 = const 7
  ret %5
}
";
    let mut m = sir::parse_module(src).unwrap();
    sir::opt::simplify(&mut m.funcs[0]);
    sir::verify_module(&m).unwrap();
    assert!(
        !m.to_string().contains("ptradd %3"),
        "one step from %0:\n{m}"
    );
}

// TRLC-LINKS: REQ-TC-050
#[test]
fn global_section_round_trip() {
    let src = "global @big: dm 65536 export section @.ext\nglobal @tab: dm 2 = [0x1, 0x2] section @.ext2\n";
    let m = sir::parse_module(src).unwrap();
    assert_eq!(m.globals[0].section.as_deref(), Some(".ext"));
    assert_eq!(m.globals[1].section.as_deref(), Some(".ext2"));
    assert_eq!(m.to_string(), src);
    assert_eq!(sir::parse_module(&m.to_string()).unwrap(), m);
}

/// Section names that are not one `@symbol` token (GCC takes any name: `-`, spaces, quotes)
/// print as quoted strings and parse back, on globals and functions; so does file-scope
/// assembly holding `"` or `\`. `--emit-sir` output of such programs used to fail to parse.
// TRLC-LINKS: REQ-TC-050
#[test]
fn quoted_section_names_round_trip() {
    let names = [
        ".data.my-buf",
        "my code",
        "a\"b\\c",
        ".ext$x",
        "seg_pmco",
        "",
    ];
    for n in names {
        let mut m = sir::Module::default();
        m.globals.push(sir::Global {
            name: "g".into(),
            space: sir::Space::Dm,
            words: 1,
            align: 1,
            wide: false,
            init: None,
            readonly: false,
            export: true,
            section: Some(n.to_string()),
            facts: Default::default(),
        });
        m.asm.push(r#"    .ascii "x\\y";"#.into());
        let t = m.to_string();
        let back = sir::parse_module(&t).unwrap_or_else(|e| panic!("{n:?}: {e}\n{t}"));
        assert_eq!(back, m, "{t}");
    }
    let src = "func @f() -> i32 export section \".text.hot-path\" {\nbb0():\n  %0: i32 = const 1\n  ret %0\n}\n";
    let m = sir::parse_module(src).unwrap();
    assert_eq!(m.funcs[0].attrs.section.as_deref(), Some(".text.hot-path"));
    assert_eq!(sir::parse_module(&m.to_string()).unwrap(), m);
}

// TRLC-LINKS: REQ-TC-050
#[test]
fn an_endless_loop_without_instructions_uses_up_its_steps() {
    let src = "func @f() {
bb0():
  br bb1()
bb1():
  br bb1()
}
";
    let m = sir::parse_module(src).unwrap();
    let mut it = sir::Interp::new(&m);
    it.fuel = 100;
    assert_eq!(it.call("f", &[]), Err(sir::interp::Trap::OutOfFuel));
}
