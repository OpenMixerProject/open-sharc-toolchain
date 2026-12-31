// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Public C library calls through the compiler, linker and target simulator.
mod simrun;

// TRLC-LINKS: REQ-TC-1646
#[test]
fn random_stream_and_seed_reset() {
    let src = r#"
#include <stdlib.h>
volatile int draws[128];
int main(void) {
    if (RAND_MAX != 2147483647) return 1;
    for (int i = 0; i < 128; ++i) {
        if (i == 32) srand(1);
        if (i == 64) srand(0);
        if (i == 96) srand(12345);
        draws[i] = rand();
    }
    return 0;
}"#;
    let opts = sharc_cc::driver::parse_args(&["-mcpu=adsp-2137x".into(), "-O2".into()]).unwrap();
    let (code, _, sim, exe) = simrun::run_c_program_opts(&[("draws.c", src)], &opts).unwrap();
    assert_eq!(code, 0);
    assert!(!exe.symbols.iter().any(|s| s.name == "_malloc"));
    let addr = exe
        .symbols
        .iter()
        .find(|s| s.name == "_draws")
        .unwrap()
        .value;
    for (block, seed) in [1u32, 1, 0, 12345].into_iter().enumerate() {
        let mut state = u64::from(seed.wrapping_sub(1));
        for i in 0..32 {
            state = state
                .wrapping_mul(0x5851_f42d_4c95_7f2d)
                .wrapping_add(0x1405_7b7e_f767_814f);
            let expected = (state >> 32) as u32 & 0x7fff_ffff;
            assert_eq!(sim.read_dm32(addr + block as u32 * 32 + i), Some(expected));
        }
    }
}

// TRLC-LINKS: REQ-TC-1646
#[test]
fn word_model_and_conversions() {
    let src = include_str!("libc_probe.c");
    for cpu in ["-mcpu=adsp-2137x", "-mcpu=adsp-2146x"] {
        let opts = sharc_cc::driver::parse_args(&[cpu.into(), "probe.c".into()]).unwrap();
        let (code, _, sim, exe) = simrun::run_c_program_opts(&[("probe.c", src)], &opts).unwrap();
        assert_eq!(code, 0);
        let result = exe
            .symbols
            .iter()
            .find(|s| s.name == "_probe_result")
            .unwrap();
        let expected = [
            32, 3, 0x12345678, 3, 1, 3, -42, 122, 37, -13, 3, 1, -26, -1, -7, 1, 1, 0x12345678,
        ];
        for (i, word) in expected.into_iter().enumerate() {
            assert_eq!(
                sim.read_dm32(result.value + i as u32),
                Some(word as u32),
                "{cpu} word {i}"
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-1646
#[test]
fn bounded_strings_and_full_word_search() {
    let src = r#"
#include <string.h>
#include <string.h>
int main(void) {
    char high[] = { 0x80000041u, 'A', 0 };
    char s[12] = "xxxxxxxxxxx";
    if (memchr(high, 'A', 1) || memchr(high, 'A', 2) != high + 1) return 1;
    if (strncmp(high, "A", 1) <= 0 || strncmp(high, "A", 0)) return 2;
    if (strchr(high, 0) != high + 2 || strrchr(high, 'A') != high + 1) return 3;
    if (strncpy(s, "abcd", 2) != s || s[2] != 'x') return 4;
    strncpy(s + 2, "c", 4);
    if (s[3] || s[4] || s[5] || s[6] != 'x') return 5;
    strcat(s, ":");
    strncat(s, "abcde", 3);
    if (strcmp(s, "abc:abc") || strstr(s, "c:a") != s + 2 || strstr(s, "") != s) return 6;
    if (strrchr(s, 'a') != s + 4 || strpbrk(s, "z:") != s + 3) return 7;
    strcpy(s, ",,a,,b;c");
    if (strcmp(strtok(s, ","), "a") || strcmp(strtok(NULL, ",;"), "b")) return 8;
    if (strcmp(strtok(NULL, ";"), "c") || strtok(NULL, ";")) return 9;
    return 0;
}"#;
    assert_eq!(simrun::run_c_program(&[("strings.c", src)]).unwrap().0, 0);
}

// TRLC-LINKS: REQ-TC-1646
#[test]
fn assert_rechecks_ndebug_and_reports_failure() {
    let src = r#"
#include <assert.h>
#define NDEBUG
#include <assert.h>
int n;
int disabled(void) { assert(++n); return n; }
#undef NDEBUG
#include <assert.h>
#include <stdlib.h>
static_assert(sizeof(int) == 1, "word");
int __sharc_putchar(int c) { ++n; return c; }
int main(void) {
    if (disabled()) exit(99);
    assert(n != 0);
    return 88;
}"#;
    let (code, _, sim, exe) = simrun::run_c_program(&[("assert.c", src)]).unwrap();
    assert_eq!(code, 1);
    let n = exe.symbols.iter().find(|s| s.name == "_n").unwrap();
    assert!(sim.read_dm32(n.value).unwrap() > 0);
}

// TRLC-LINKS: REQ-TC-1492
#[test]
fn format_dsp_words() {
    let src = r#"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
int main(void) {
    char buf[32];
    uint32_t word = 0x8034abcd;
    uint64_t index = 4294967297ULL;
    snprintf(buf, sizeof buf, "0x%08" PRIx32 " %" PRIu64, word, index);
    return strcmp(buf, "0x8034abcd 4294967297");
}"#;
    assert_eq!(simrun::run_c_program(&[("words.c", src)]).unwrap().0, 0);
}

// TRLC-LINKS: REQ-TC-062
#[test]
fn exponent_scaling_and_nearest_even_quotient() {
    let src = r#"
#include <math.h>
#include <limits.h>
int main(void) {
    int q;
    if (scalbln(-1.25, 3L) != -10 || scalblnf(1, LONG_MIN) != 0) return 1;
    if (remquof(7, -2, &q) != -1 || q != -4) return 2;
    if (remquo(-5, 2, &q) != -1 || q != -2) return 3;
    if (remquol(3, 4, &q) != -1 || q != 1) return 4;
    if (remquof(2, 4, &q) != 2 || q) return 5;
    if (remquof(0x1p100f, 3, &q) != 1 || (q & 7) != 5) return 6;
    if (!signbit(remquof(-4, 2, &q)) || q != -2) return 7;
    if (!isnan(remquof(1, 0, &q))) return 8;
    if ((scalblnf)(-1.25f, 3L) != -10 || (scalblnf)(1, LONG_MIN) != 0) return 9;
    return 0;
}"#;
    assert_eq!(simrun::run_c_program(&[("math.c", src)]).unwrap().0, 0);
}
