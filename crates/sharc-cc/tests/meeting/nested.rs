// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Random functions with a loop in a loop. The inner one often runs no round, and what it reads
//! beside its counter stays the same: a coefficient, a member of a structure. Reading that ahead
//! is right only when the word surely exists.

use super::Rng;

/// A word near the start of what a pointer is to, or one that the outer loop picks.
fn word(rng: &mut Rng) -> String {
    let base = rng.pick(&["p", "q", "g"]);
    let at = rng.pick(&["0", "0", "1", "2", "3", "c", "c & 3"]);
    format!("{base}[{at}]")
}

/// What a round of the outer loop accesses beside the inner loop: for certain, on one way, as a
/// volatile word, or not at all.
fn beside(rng: &mut Rng) -> String {
    let read = word(rng);
    match rng.below(6) {
        0 => String::new(),
        1 => format!("if (c & 1) s += {read};\n"),
        2 => format!("s += *(volatile T *)&{read};\n"),
        3 => format!("{read} = s;\n"),
        _ => format!("s += {read};\n"),
    }
}

/// The C of nested function number `seed`, with the arguments of [`super::function`]'s.
pub fn nested(seed: u64) -> String {
    let rng = &mut Rng::new(seed ^ 0x2E57);
    let rounds = rng.pick(&["a & 3", "r[0]", "r[1] & 1", "z & 1", "a - 3", "0"]);
    let [first, then] = [0; 2].map(|_| beside(rng));
    let [read, other] = [0; 2].map(|_| word(rng));
    let step = rng.pick(&[
        "s = s * 3 + {read}",
        "s += {read} * st[k & 7]",
        "s ^= {read} + k",
    ]);
    let step = step.replace("{read}", &read);
    let more = match rng.below(4) {
        0 => format!("s += {other};\n"),
        1 => format!("{other} = s;\n"),
        2 => "out[k & 7] ^= s;\n".into(),
        _ => String::new(),
    };
    let keep = rng.pick(&["out[c & 7] = s;\n", "sum += s;\n", "p[c] = s;\n"]);
    format!(
        "typedef unsigned T;\ntypedef T P;\nT st[64], out[64];\n\
         T f(P *p, P *q, P *g, int *r, int n, int a, int z)\n{{\n\
         T sum = 0;\nfor (int c = 0; c < n; c++) {{\nT s = c;\nint m = {rounds};\n{first}\
         for (int k = 0; k < m; k++) {{\n{step};\n{more}}}\n{then}{keep}}}\nreturn sum;\n}}\n"
    )
}
