// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The memory and string functions of libsharc-rt (rt.c, string.c), compiled at -Os and -O2 for all
//! processors and run in the `sharc` simulator, against a model of each on an array: every
//! small distance and length, overlapping where the function allows it. The translation
//! validation leaves several machine steps of these loops undecided
//! (docs/translation-validation.md), so these runs are what checks them.

mod simrun;
use sir::interp::Val;
use sir::Type;

/// The array of a call: the last destination ends at word 29.
const WORDS: usize = 32;

/// One call on the array `arena`, whose word `i` holds `i + 1`.
#[derive(Clone, Copy, Debug)]
struct Case {
    function: Function,
    /// The word the destination (or first) argument points to.
    d: usize,
    /// The word the source (or second) argument points to.
    s: usize,
    n: usize,
}

#[derive(Clone, Copy, Debug)]
#[repr(u32)]
enum Function {
    Memcpy,
    Memmove,
    Memset,
    Strcpy,
    Strlen,
    Strcmp,
    Memcmp,
}
use Function::{Memcmp, Memcpy, Memmove, Memset, Strcmp, Strcpy, Strlen};

const DRIVER: &str = "
int arena[32];
void *(*volatile f_memcpy)(void *restrict, const void *restrict, unsigned) = memcpy;
void *(*volatile f_memmove)(void *, const void *, unsigned) = memmove;
void *(*volatile f_memset)(void *, int, unsigned) = memset;
char *(*volatile f_strcpy)(char *, const char *) = strcpy;
unsigned (*volatile f_strlen)(const char *) = strlen;
int (*volatile f_strcmp)(const char *, const char *) = strcmp;
int (*volatile f_memcmp)(const void *, const void *, unsigned) = memcmp;

static int call(int f, int *d, int *s, int n)
{
    switch (f) {
    case 0: return (int *)f_memcpy(d, s, n) - arena;
    case 1: return (int *)f_memmove(d, s, n) - arena;
    case 2: return (int *)f_memset(d, 0x80000001, n) - arena;
    case 3: s[n] = 0; return (int *)f_strcpy((char *)d, (char *)s) - arena;
    case 4: s[n] = 0; return f_strlen((char *)s);
    case 5: s[n] = 0; return f_strcmp((char *)d, (char *)s);
    default: return f_memcmp(d, s, n);
    }
}

int go(int f, int d, int s, int n)
{
    for (int i = 0; i < 32; i++)
        arena[i] = f < 5 ? i + 1 : i % 4 + 1;
    if (f >= 5)
        arena[n * 4] = 0x80000000;
    return call(f, arena + d, arena + s, n);
}
";

/// The array before the call: counting up, or for the comparisons in runs of four words that
/// are alike except for one word with the sign bit.
fn before(c: &Case) -> [u32; WORDS] {
    let mut a: [u32; WORDS] = std::array::from_fn(|i| i as u32 + 1);
    if matches!(c.function, Strcmp | Memcmp) {
        a = std::array::from_fn(|i| i as u32 % 4 + 1);
        a[c.n * 4] = 0x8000_0000;
    }
    a
}

/// The order of the first words that differ, as -1, 0 or 1.
fn order(x: &[u32], y: &[u32]) -> u32 {
    x.cmp(y) as i32 as u32
}

/// The array after the call `c`, and its result (a pointer as the index of its word).
fn model(c: &Case) -> Vec<u32> {
    let Case { function, d, s, n } = *c;
    let mut a = before(c);
    if matches!(function, Strcpy | Strlen | Strcmp) {
        a[s + n] = 0;
    }
    let string = |a: &[u32], at: usize| {
        let end = a[at..].iter().position(|w| *w == 0).unwrap();
        a[at..=at + end].to_vec()
    };
    let result = match function {
        Memcpy | Memmove => {
            a.copy_within(s..s + n, d);
            d as u32
        }
        Memset => {
            a[d..d + n].fill(0x8000_0001);
            d as u32
        }
        Strcpy => {
            let text = string(&a, s);
            a[d..d + text.len()].copy_from_slice(&text);
            d as u32
        }
        Strlen => string(&a, s).len() as u32 - 1,
        Strcmp => order(&string(&a, d), &string(&a, s)),
        Memcmp => order(&a[d..d + n], &a[s..s + n]),
    };
    a.into_iter().chain([result]).collect()
}

/// The calls with the distances `d` and `s` and the length `n`: `memmove` and the comparisons
/// on ranges that may overlap, `memcpy` and `strcpy` on ranges that do not meet, in both
/// orders.
fn calls(d: usize, s: usize, n: usize) -> Vec<Case> {
    let one = |function, d, s| Case { function, d, s, n };
    // the string of strcmp's first argument ends inside the array, at the second's end
    let mut all = vec![
        one(Memmove, d, s),
        one(Memcmp, d, s),
        one(Strcmp, d.min(s), s),
        one(Memcpy, d + 8 + n, s),
        one(Strcpy, d + 8 + n, s),
    ];
    if d + n < s + 8 {
        all.extend([one(Memcpy, d, s + 8), one(Strcpy, d, s + 8)]);
    }
    if s == 0 {
        all.extend([one(Memset, d, 0), one(Strlen, 0, d)]);
    }
    all
}

/// Every distance and length up to 7 words.
fn cases() -> Vec<Case> {
    (0..8 * 8 * 8)
        .flat_map(|k| calls(k / 64, k / 8 % 8, k % 8))
        .collect()
}

/// Runs every case with the library compiled with `flags` and compares it with its model.
fn compare(cases: &[Case], flags: [&str; 2]) {
    let o = sharc_cc::driver::parse_args(&flags.map(String::from)).unwrap();
    let src = format!("{}{}{DRIVER}", libsharc_rt::RT_C, libsharc_rt::STRING_C);
    let asm = sharc_cc::driver::to_asm(&src, "rt.c", &o).unwrap();
    let l = simrun::build_for(&asm, "_go", o.cpu).unwrap();
    let arena = l.sym("_arena");
    for c in cases {
        let args = [c.function as u32, c.d as u32, c.s as u32, c.n as u32].map(Val::W);
        let (words, on_stack) = simrun::layout(&args, &[Type::I32; 4], 4);
        let (result, _, _, s) = simrun::run(&l, &words, on_stack).unwrap();
        let after = (arena..arena + WORDS as u32).map(|a| s.read_dm32(a).unwrap());
        let got: Vec<u32> = after.chain([result]).collect();
        assert_eq!(got, model(c), "{flags:?}: {c:?}");
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-475
#[test]
fn memory_and_string_functions_at_both_levels_on_all_processors() {
    let cases = cases();
    assert_eq!(cases.len(), 3544);
    for cpu in [
        "-mcpu=adsp-2137x",
        "-mcpu=adsp-2146x",
        "-mcpu=adsp-21489",
        "-mcpu=adsp-2156x",
    ] {
        for level in ["-Os", "-O2"] {
            compare(&cases, [level, cpu]);
        }
    }
}

/// Direct constant calls use the sequencer, keep full words and evaluate each
/// argument once. Whole local objects and variable counts can use the runtime fill.
// TRLC-LINKS: REQ-TC-475, REQ-TC-053
#[test]
fn fixed_audio_blocks() {
    let src = r#"
#include <string.h>
unsigned a[18], b[18];
volatile unsigned length = 1;
void copy(unsigned *d, unsigned *s) { memcpy(d, s, 16 * sizeof(float)); }
int main(void) {
    unsigned *p = a + 1, *q = b + 1;
    unsigned local[5];
    if (memset(local, 0x12345678, sizeof local) != local) return 4;
    if (local[0] != 0x12345678 || local[4] != 0x12345678) return 5;
    if (memset(p++, 0x89abcdef, 16) != a + 1 || p != a + 2) return 1;
    if (memcpy(q++, p++, 0) != b + 1 || q != b + 2 || p != a + 3) return 2;
    memset(a + 9, 0x12345678, length);
    copy(b + 1, a + 1);
    for (int i = 1; i <= 16; i++)
        if (b[i] != (i == 9 ? 0x12345678 : 0x89abcdef)) return 3;
    return a[0] || b[0] || a[17] || b[17];
}"#;
    // Mixed builds put the C++ compatibility headers ahead of the built-ins
    // even when compiling a C translation unit.
    for (level, mixed) in [("-Os", false), ("-O2", false), ("-O2", true)] {
        let mut opts =
            sharc_cc::driver::parse_args(&["-mcpu=adsp-2137x".into(), level.into()]).unwrap();
        if mixed {
            opts.include_dirs.push(format!(
                "{}/../../tools/sharc-cxx/include",
                env!("CARGO_MANIFEST_DIR")
            ));
        }
        let asm = sharc_cc::driver::to_asm(src, "blocks.c", &opts).unwrap();
        assert!(asm.contains("LCNTR = 16, DO"), "{asm}");
        let (code, _, _, exe) = simrun::run_c_program_opts(&[("blocks.c", src)], &opts).unwrap();
        assert_eq!(code, 0);
        assert!(exe.symbols.iter().any(|s| s.name == "_memset"));
        assert!(!exe
            .symbols
            .iter()
            .any(|s| matches!(s.name.as_str(), "_memcpy" | "_memmove" | "_memcmp")));
    }
}

/// The C++ bridge declares addresses as unsigned, including the result.
// TRLC-LINKS: REQ-TC-475
#[test]
fn lowered_word_addresses() {
    let src = r#"
unsigned memcpy(unsigned,unsigned,unsigned) __attribute__((sharc_block));
unsigned memcpy(unsigned d,unsigned s,unsigned n);
unsigned a[] = {9, 8, 7, 6, 5, 4}, b[7];
int main(void) {
    unsigned d = (unsigned)(b + 1);
    if (memcpy(d, (unsigned)(a + 1), 20u / 4u) != d) return 1;
    for (unsigned i = 1; i <= 5; i++) if (b[i] != a[i]) return 2;
    return b[0] || b[6];
}"#;
    let opts = sharc_cc::driver::parse_args(&["-mcpu=adsp-2137x".into(), "-Os".into()]).unwrap();
    let (code, _, _, exe) = simrun::run_c_program_opts(&[("words.c", src)], &opts).unwrap();
    assert_eq!(code, 0);
    assert!(!exe.symbols.iter().any(|s| s.name == "_memcpy"));
}

/// Forwarding the map result must not turn a forward copy into a snapshot
/// when the destination overlaps the source. Include odd starts and canaries.
// TRLC-LINKS: REQ-TC-052, REQ-TC-054
#[test]
fn map_then_copy() {
    let src = r#"
float arena[52];
void scale(float *left, float *right, float gain) {
    for (int i = 0; i < 16; ++i) left[i] *= gain;
    for (int i = 0; i < 16; ++i) right[i] = left[i];
}"#;
    for internal in [false, true] {
        let mut flags = vec!["-mcpu=adsp-2137x".into(), "-O2".into()];
        if internal {
            flags.push("-finternal-pointers".into());
        }
        let opts = sharc_cc::driver::parse_args(&flags).unwrap();
        let asm = sharc_cc::driver::to_asm(src, "scale.c", &opts).unwrap();
        assert_eq!(asm.contains("BIT SET MODE1"), internal, "{asm}");
        let linked = simrun::build_for(&asm, "_scale", opts.cpu).unwrap();
        let start = linked.sym("_arena");
        for dst in [0, 1, 2, 16, 17, 18, 19, 32, 33, 34] {
            let mut sim = simrun::load(&linked.exe).unwrap();
            let mut words: Vec<_> = (0..52).map(|i| (i as f32 - 22.5).to_bits()).collect();
            sim.write_dm32(start, &words).unwrap();
            sim.write_dm32(
                linked.sym("__t_args"),
                &[start + 17, start + dst, 0.75f32.to_bits()],
            )
            .unwrap();
            for v in &mut words[17..33] {
                *v = (f32::from_bits(*v) * 0.75).to_bits();
            }
            for i in 0..16 {
                words[dst as usize + i] = words[17 + i];
            }
            sim.core.pc = linked.sym("_start");
            let mut cycles = 0;
            while !sim.core.idle {
                cycles += sim.step(&mut sharc::NullBus).unwrap();
                assert!(cycles < 1000);
            }
            // Includes the common indirect-call stub. A separate copy loop
            // costs another 16 reads and fails either budget.
            if dst.abs_diff(17) >= 16 {
                let limit = if internal { 110 } else { 125 };
                assert!(cycles <= limit, "internal={internal}: {cycles} > {limit}");
            }
            for (i, w) in words.iter().enumerate() {
                assert_eq!(
                    sim.read_dm32(start + i as u32).unwrap(),
                    *w,
                    "internal={internal} dst={dst} word={i}"
                );
            }
        }
    }
}

/// X32's monitor buffers are consecutive rows of the same internal array.
// TRLC-LINKS: REQ-TC-052, REQ-TC-054
#[test]
fn adjacent_audio_rows() {
    let src = r#"
float rows[18];
void process(float *p, float gain) {
    for (int i = 0; i < 8; ++i) p[i] = gain * p[i];
    for (int i = 0; i < 8; ++i) p[i+8] = p[i];
}
int main(void) {
    for (int i = 1; i <= 8; ++i) rows[i] = i;
    process(rows + 1, -0.5f);
    for (int i = 1; i <= 8; ++i)
        if (rows[i] != -0.5f * i || rows[i+8] != rows[i]) return i;
    return rows[0] != 0 || rows[17] != 0;
}"#;
    let opts = sharc_cc::driver::parse_args(&[
        "-mcpu=adsp-2137x".into(),
        "-O2".into(),
        "-finternal-pointers".into(),
    ])
    .unwrap();
    let asm = sharc_cc::driver::to_asm(src, "rows.c", &opts).unwrap();
    let process = asm
        .split_once("_process:")
        .unwrap()
        .1
        .split_once(".size")
        .unwrap()
        .0;
    assert_eq!(process.matches("LCNTR").count(), 1, "{process}");
    assert!(process.contains("BIT SET MODE1"), "{process}");
    let (code, _, _, _) = simrun::run_c_program_opts(&[("rows.c", src)], &opts).unwrap();
    assert_eq!(code, 0);
}

/// X32 delay lines live in SDRAM. Only internal RAM supports SIMD on the 21371.
// TRLC-LINKS: REQ-TC-475
#[test]
fn external_delay_line() {
    let src = r#"
#include <string.h>
unsigned line[20] __attribute__((section(".ext")));
int main(void) {
    unsigned in[16], out[16];
    for (int i = 0; i < 16; ++i) in[i] = 0x81230000u + i;
    memset(line, 0x12345678, 20);
    for (int i = 0; i < 20; ++i) if (line[i] != 0x12345678) return 1;
    memcpy(line + 1, in, 16);
    memmove(line + 2, line + 1, 15);
    if (memcmp(in, line + 2, 15)) return 2;
    memmove(line, line + 2, 15);
    memcpy(out, line, 15);
    for (int i = 0; i < 15; ++i) if (out[i] != in[i]) return 3;
    if (memcmp(line, in, 16) >= 0 || line[17] != 0x12345678) return 4;
    return 0;
}"#;
    let opts = sharc_cc::driver::parse_args(&["-mcpu=adsp-2137x".into()]).unwrap();
    let (code, _, sim, _) = simrun::run_c_program_opts(&[("delay.c", src)], &opts).unwrap();
    assert_eq!(sim.cpu(), opts.cpu);
    assert_eq!(code, 0);
}

/// Check each lane in the first, interior and last group, and the scalar tail.
// TRLC-LINKS: REQ-TC-475
#[test]
fn first_unsigned_mismatch_wins() {
    let src = r#"
#include <string.h>
static unsigned a[16], b[16];
int main(void) {
    unsigned i;
    for (i = 0; i < 15; ++i) {
        a[i] = 0x80000000u;
        b[i + 1] = 0xffffffffu;
        if (memcmp(a, b, i) != 0) return 1;
        if (memcmp(a, b, 15) <= 0 || memcmp(b, a, 15) >= 0) return 2;
        a[i] = b[i + 1] = 0;
    }
    return 0;
}"#;
    for cpu in ["-mcpu=adsp-2137x", "-mcpu=adsp-2146x", "-mcpu=adsp-2156x"] {
        let o = sharc_cc::driver::parse_args(&[cpu.into(), "order.c".into()]).unwrap();
        let result = simrun::run_c_program_opts(&[("order.c", src)], &o).unwrap();
        assert_eq!(result.0, 0, "{cpu}");
    }
}

/// Count core cycles from entry to the caller's first instruction. Use the
/// normal runtime build and same-bank DM, including all prologue and tail work.
// TRLC-LINKS: REQ-TC-475
#[test]
fn block_memory_cycles() {
    for cpu in ["-mcpu=adsp-2137x", "-mcpu=adsp-2146x", "-mcpu=adsp-2156x"] {
        let mut o = sharc_cc::driver::runtime_opts();
        o.cpu = sharc_cc::driver::parse_args(&[cpu.into()]).unwrap().cpu;
        let src = format!("{}\nunsigned arena[520];", libsharc_rt::RT_C);
        let asm = sharc_cc::driver::to_asm(&src, "rt.c", &o).unwrap();
        // Entry-to-return ceilings at 1, 16, 63, 64 and 256 words (~10% slack).
        for (name, classic, plus) in [
            ("_memcpy", [17, 47, 111, 100, 311], [29, 59, 81, 74, 179]),
            ("_memset", [13, 29, 55, 56, 162], [23, 40, 53, 54, 160]),
            ("_memmove", [17, 55, 120, 109, 320], [29, 71, 94, 86, 192]),
            ("_memcmp", [25, 70, 210, 190, 666], [33, 85, 201, 177, 547]),
        ] {
            let budgets = if cpu == "-mcpu=adsp-2156x" {
                plus
            } else if cpu == "-mcpu=adsp-2137x" {
                // SDRAM dispatch and the 09000014-safe store outside the delay slot.
                classic.map(|limit| limit + if name == "_memset" { 6 } else { 4 })
            } else {
                classic
            };
            let l = simrun::build_for(&asm, name, o.cpu).unwrap();
            for n in [0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 31, 63, 64, 255, 256] {
                let mut sim = simrun::load(&l.exe).unwrap();
                let a = l.sym("_arena");
                let mut data: Vec<u32> = (0..520).map(|i| 0x80000000 + i).collect();
                let d = if name == "_memmove" { 2 } else { 261 };
                let b = if name == "_memset" { 0x87654321 } else { a + 1 };
                if name == "_memcmp" {
                    data.copy_within(1..1 + n, d);
                }
                sim.write_dm32(a, &data).unwrap();
                sim.write_dm32(l.sym("__t_args"), &[a + d as u32, b, n as u32])
                    .unwrap();
                sim.core.pc = l.sym("_start");
                let mut bus = sharc::NullBus;
                let entry = l.sym(name);
                while sim.core.pc != entry {
                    sim.step(&mut bus).unwrap();
                }
                let ret = sim.read_dm32(sim.core.dag.i[6] - 1).unwrap() + 1;
                let mut cycles = 0;
                while sim.core.pc != ret {
                    cycles += sim.step(&mut bus).unwrap();
                    assert!(cycles < 20000, "{name} {n}");
                }
                let limit = match n {
                    1 => budgets[0],
                    5 | 8 if cpu == "-mcpu=adsp-2137x" && name == "_memcpy" => 32,
                    16 => budgets[1],
                    63 => budgets[2],
                    64 => budgets[3],
                    256 => budgets[4],
                    _ => 20000,
                };
                assert!(cycles <= limit, "{cpu} {name} {n}: {cycles} > {limit}");
                eprintln!("{cpu} {name} {n}: {cycles}");
                if name == "_memset" {
                    data[d..d + n].fill(b);
                } else {
                    data.copy_within(1..1 + n, d);
                }
                for (i, word) in data.iter().enumerate() {
                    assert_eq!(
                        sim.read_dm32(a + i as u32),
                        Some(*word),
                        "{cpu} {name} {n} word {i}"
                    );
                }
            }
        }
    }
}
