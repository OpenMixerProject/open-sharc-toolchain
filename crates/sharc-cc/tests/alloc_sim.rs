// ENGMODEL-OWNER-UNIT: FU-TC-CC
// SPDX-License-Identifier: MIT
//! The lazy SHARC word heap, linked normally and executed by the simulator.

mod simrun;

use sharc_cc::driver::{self, Opts};

const PROGRAM: &str = r#"
#include <stdlib.h>
int main(void)
{
    unsigned *a, *b, *c, *d, *p;
    unsigned i, n;
    void *slots[128];
    if (heap_space_unused(0) != 4094 || heap_space_unused(1) != -1) return 28;
    free(0);
    if (malloc(0) || calloc(0, 4) || calloc(4, 0) || realloc(0, 0)) return 1;
    if (malloc(~0u) || malloc(~0u - 1u) || malloc(4095)) return 2;
    if (calloc(0x80000001u, 2) || calloc(~0u, ~0u)) return 3;
    a = malloc(7);
    b = malloc(9);
    c = malloc(5);
    if (!a || !b || !c || ((unsigned)a & 1) || ((unsigned)b & 1) ||
        ((unsigned)c & 1)) return 4;
    for (i = 0; i < 7; i++) a[i] = 101 + i;
    for (i = 0; i < 9; i++) b[i] = 201 + i;
    for (i = 0; i < 5; i++) c[i] = 301 + i;
    /* Growth blocked by b must move and preserve data. */
    d = realloc(a, 41);
    if (!d || d == a || ((unsigned)d & 1)) return 5;
    for (i = 0; i < 7; i++) if (d[i] != 101 + i) return 6;
    for (i = 0; i < 9; i++) if (b[i] != 201 + i) return 7;
    if (realloc(d, ~0u) || realloc(d, 4094)) return 8;
    for (i = 0; i < 7; i++) if (d[i] != 101 + i) return 9;
    /* Shrink releases a reusable tail, which calloc must clear on reuse. */
    if (realloc(d, 7) != d) return 10;
    a = calloc(3, 7);
    if (!a) return 11;
    for (i = 0; i < 21; i++) if (a[i]) return 12;
    free(a);
    free(c);
    free(b);
    free(d);
    /* Full-capacity request proves the heap has completely coalesced. */
    a = malloc(4094);
    if (!a || malloc(1)) return 13;
    if (heap_space_unused(0) != 0) return 29;
    a[0] = 17; a[4093] = 29;
    if (realloc(a, 4095) || a[0] != 17 || a[4093] != 29) return 14;
    free(a);
    a = malloc(31); b = malloc(33); c = malloc(35);
    if (!a || !b || !c) return 15;
    for (i = 0; i < 31; i++) a[i] = i + 71;
    free(b);
    /* The middle block and the tail each own a header. */
    if (heap_space_unused(0) != 4096 - 34 - 38 - 4) return 30;
    /* Adjacent free block can satisfy growth without moving. */
    if (realloc(a, 61) != a) return 16;
    if (heap_space_unused(0) != 4096 - 64 - 38 - 4) return 31;
    for (i = 0; i < 31; i++) if (a[i] != i + 71) return 17;
    free(c);
    if (realloc(a, 0)) return 18;
    /* Exhaust using odd requests; no live blocks may overlap. */
    n = 0;
    while (n < 128) {
        p = malloc(63);
        if (!p) break;
        if ((unsigned)p & 1) return 19;
        slots[n] = p;
        for (i = 0; i < 63; i++) p[i] = n * 100 + i;
        n++;
    }
    if (!n || n == 128 || malloc(63)) return 20;
    for (unsigned j = 0; j < n; j++) {
        p = slots[j];
        for (i = 0; i < 63; i++) if (p[i] != j * 100 + i) return 21;
    }
    /* Free alternating blocks, then the gaps, exercising both merge directions. */
    for (i = 0; i < n; i += 2) free(slots[i]);
    for (i = 1; i < n; i += 2) free(slots[i]);
    a = calloc(4094, 1);
    if (!a || malloc(1)) return 22;
    for (i = 0; i < 4094; i++) if (a[i]) return 23;
    free(a);
    a = realloc(0, 3);
    if (!a) return 24;
    /* Real two-word aligned loads/stores, not only pointer low-bit checks. */
    *(volatile __f40 *)a = 0x1.234567p+3;
    if (*(volatile __f40 *)a != 0x1.234567p+3) return 25;
    free(a);
    /* A two-word remainder is too small for a header plus a payload. */
    a = malloc(4091);
    if (!a || malloc(1) || realloc(a, 4089) != a) return 26;
    b = malloc(1);
    if (!b || malloc(1)) return 27;
    free(b);
    free(a);
    if (heap_space_unused(0) != 4094) return 32;
    return 0;
}
"#;

// TRLC-LINKS: REQ-TC-1645
#[test]
fn word_heap_allocation_and_reuse() {
    for cpu in ["-mcpu=adsp-2137x", "-mcpu=adsp-2146x", "-mcpu=adsp-2156x"] {
        let o = driver::parse_args(&["-O2".into(), cpu.into(), "alloc.c".into()]).unwrap();
        let (code, _, _, _) = simrun::run_c_program_opts(&[("alloc_test.c", PROGRAM)], &o)
            .unwrap_or_else(|e| panic!("{cpu}: {e}"));
        assert_eq!(code, 0, "{cpu}: heap check {code}");
    }
}

// TRLC-LINKS: REQ-TC-1645
#[test]
fn unused_heap_is_not_linked() {
    let (_, _, _, exe) = simrun::run_c_program_opts(
        &[("no_heap.c", "int main(void) { return 0; }")],
        &Opts::default(),
    )
    .unwrap();
    for name in ["_malloc", "_calloc", "_realloc", "_free"] {
        assert!(exe.symbols.iter().all(|s| s.name != name), "{name}");
    }
}
