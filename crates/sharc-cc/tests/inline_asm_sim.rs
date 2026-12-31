// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Inline assembly with operands (`asm("..." : outputs : inputs : clobbers)`, constraints
//! in `sharc_cc::isel`): C programs run in the `sharc` simulator against expected values.

mod simrun;

const SRC: &str = r#"
int out[16];
int data[8] = { 10, 20, 30, 40, 50, 60, 70, 80 };

int add(int a, int b)
{
    int r;
    asm("%0 = %1 + %2;" : "=r"(r) : "r"(a), "r"(b));
    return r;
}

float fma3(float a, float b, float c)
{
    float r;
    /* The output is written before the last input is read: never the same register. */
    asm("%F0 = %F1 * %F2;\n%F0 = %F0 + %F3;" : "=r"(r) : "r"(a), "r"(b), "r"(c));
    return r;
}

int addk(int x)
{
    asm("%0 = %0 + %1;" : "+r"(x) : "r"(5));
    return x;
}

int load_at(int *p)
{
    int r;
    asm("%0 = DM(%2, %1);" : "=r"(r) : "i"(p), "n"(3));
    return r;
}

int *step2(int *p)
{
    asm("MODIFY(%0, 2);" : "+i"(p));
    return p;
}

int keep_across_clobbers(int a, int b)
{
    int t = a * 3, u = b - 1;
    asm("R0 = 0; R1 = 0; R2 = 0; R3 = 7; R4 = 0; R8 = 0; R12 = 0;"
        : : : "R0", "R1", "R2", "R3", "R4", "R8", "R12");
    return t + u;
}

int sum_loop(int n)
{
    int s = 0;
    for (int k = 0; k < n; k++) {
        int v;
        asm("%0 = DM(0, %1);" : "=r"(v) : "i"(&data[k]));
        s += v;
    }
    return s;
}

int main(void)
{
    union { float f; int w; } u;
    out[0] = add(40, 2);
    u.f = fma3(1.5f, 4.0f, 0.25f);
    out[1] = u.w;
    out[2] = addk(37);
    out[3] = load_at(data);
    out[4] = *step2(data + 1);
    out[5] = keep_across_clobbers(11, 5);
    out[6] = sum_loop(8);
    return 0;
}
"#;

// TRLC-LINKS: REQ-TC-070
#[test]
fn inline_asm_operands_in_simulator() {
    let (_, _, s, exe) = simrun::run_c_program(&[("asm.c", SRC)]).unwrap();
    let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    let got: Vec<u32> = (0..7).map(|k| s.read_dm32(a + k).unwrap()).collect();
    let want = [42, 6.25f32.to_bits(), 42, 40, 40, 37, 360];
    assert_eq!(got, want);
}

/// Under pressure the allocator reloads 73 just before the asm. It must not
/// put it in R0, which the first instruction overwrites with 40.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn rematerialized_input_survives_early_clobbers() {
    let src = r#"
int main(void) {
    int r = 0;
    for (int k = 0; k < 4; ++k) {
        asm volatile("NOP;" : : : "R0", "R1", "R2", "R4", "R8", "R12");
        asm volatile("R0 = %1; R1 = %2; R2 = %3; R3 = %4; R4 = %5; R5 = %6; R6 = %7; %0 = %8;"
            : "=r"(r)
            : "r"(40), "r"(k), "r"(6), "r"(7), "r"(8), "r"(9), "r"(10), "r"(73)
            : "R0", "R1", "R2", "R3", "R4", "R5", "R6");
    }
    return r;
}
"#;
    let opts = sharc_cc::driver::parse_args(&["-mcpu=adsp-2137x".into(), "-Os".into()]).unwrap();
    let (result, ..) = simrun::run_c_program_opts(&[("asm.c", src)], &opts).unwrap();
    assert_eq!(result, 73);
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-070
#[test]
fn register_seeds_in_counted_loops() {
    use sharc_cc::driver::{parse_args, to_asm};
    use sir::arith::{f32_to_40, f40_to_32, frecips, frsqrts, Boundary};
    let source = r#"
float x[5] = {0.25f, 1.5f, 3.f, 7.f, 12.f}, y[5];
volatile int n = 5;
__attribute__((noinline)) void seed(int count) {
    for (int i = 0; i < count; ++i) {
        float r;
        asm("%F0 = RECIPS %F1;" : "=r"(r) : "r"(x[i]));
        y[i] = r;
    }
}
int main(void) { seed(n); return 0; }
"#;
    let opts = parse_args(&["-O2".into()]).unwrap();
    for (op, seed) in [
        ("RECIPS", frecips as fn(u64, Boundary) -> u64),
        ("RSQRTS", frsqrts),
    ] {
        let src = source.replace("RECIPS", op);
        let asm = to_asm(&src, "seed.c", &opts).unwrap();
        assert!(asm.contains("UNTIL LCE"), "{asm}");
        let (_, _, sim, exe) = simrun::run_c_program_opts(&[("seed.c", &src)], &opts).unwrap();
        let y = exe.symbols.iter().find(|s| s.name == "_y").unwrap().value;
        for (i, x) in [0.25f32, 1.5, 3., 7., 12.].into_iter().enumerate() {
            let want = f40_to_32(seed(f32_to_40(x.to_bits()), Boundary::B32));
            assert_eq!(sim.read_dm32(y + i as u32).unwrap(), want, "{op} {i}");
        }
    }
    let compound = source.replace("%F1;", "%F1; NOP;");
    assert!(!to_asm(&compound, "seed.c", &opts)
        .unwrap()
        .contains("UNTIL LCE"));
}

/// Constraint errors are reported, not miscompiled.
#[test]
fn inline_asm_rejects_unsupported_operands() {
    let o = sharc_cc::driver::Opts::default();
    for (src, msg) in [
        (
            "int f(int a) { int r; asm(\"%0 = %1;\" : \"=m\"(r) : \"r\"(a)); return r; }",
            "output constraint",
        ),
        (
            "int f(int a) { int r, q; asm(\"\" : \"=r\"(r), \"=r\"(q) : \"r\"(a)); return r + q; }",
            "at most one output",
        ),
        (
            "int f(int a) { asm(\"\" : : \"r\"(a) : \"I7\"); return a; }",
            "cannot clobber",
        ),
        (
            "int f(int a) { asm(\"%0\" : : \"n\"(a)); return a; }",
            "must be a constant",
        ),
    ] {
        let e = sharc_cc::driver::to_asm(src, "e.c", &o).unwrap_err();
        assert!(e.contains(msg), "{}: {}", src, e);
    }
}
