// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* sqrtf (C11 7.12.7.5). Correctly rounded. */
#ifdef __SHARC__
/* As in isel/fdiv.rs::fsqrt_exact, three 40-bit Newton steps from RSQRTS.
 * With |e0| <= 1/16, |e'| <= e^2 (3+|e|)/2 + 2^-29 (rounding), so
 * |e3| < 2^-27. Truncating the estimate's guard byte therefore gives the
 * nearest float or its predecessor. We need no bias or FIX conversion. */
asm(
#ifdef SHARC_RUNTIME_ROOT
"    .global __sharc_fsqrt;\n"
"    .type __sharc_fsqrt, @function;\n"
"__sharc_fsqrt:\n"
#else
"    .global _sqrtf;\n"
"    .type _sqrtf, @function;\n"
"_sqrtf:\n"
#endif
/* MANT returns 0 for zero and -1 for NaN or infinity. A normal seed
 * has the hidden bit set and a clear guard byte, so adding one stays negative. */
"    F4 = RSQRTS F4, R0 = R4;\n"
"    R12 = MANT F4, I12 = DM(M7, I6);\n"
"    R12 = R12 + 1;\n"
"    R1 = 0x3f000000;\n"
"    IF GE JUMP .Lsqrt_special (DB);\n"
"    R8 = 0x40400000;\n"
"    R2 = LSHIFT R0 BY 23;\n"
"    BIT CLR MODE1 0x10000;\n"
"    BTST R0 BY 23;\n"
"    F12 = F0 * F4;\n"
"    F12 = F12 * F4;\n"
"    F4 = F1 * F4, F12 = F8 - F12;\n"
"    F4 = F4 * F12;\n"
"    F12 = F0 * F4;\n"
"    F12 = F12 * F4;\n"
"    F4 = F1 * F4, F12 = F8 - F12;\n"
"    F4 = F4 * F12;\n"
/* In the final step refine g = x*y directly as (g/2)*(3-g*y).
 * The parallel register move keeps all 40 bits of y. */
"    F4 = F0 * F4, R12 = R4;\n"
"    F12 = F12 * F4;\n"
"    F4 = F1 * F4, F12 = F8 - F12;\n"
"    F4 = F4 * F12;\n"
"    BIT SET MODE1 0x10000;\n"
/* q is the truncated 24-bit significand. At its scale the exact square
 * is N = significand(x) << (23 + parity(unbiased exponent)). Only the
 * low word matters: |N-q(q+1)| < 2^26, even across an exact power of
 * four (both square scales then have low word zero). No midpoint ties. */
"    IF SZ R2 = R2 + R2;\n"
"    R1 = FEXT R4 BY 0:23;\n"
"    R1 = BSET R1 BY 23;\n"
/* Doubling the wrapped difference puts its sign in carry. Adding carry
 * to the estimate rounds it up exactly when q(q+1) < N and clears the
 * guard byte even when rounding down. */
"    R4 = R1 + 1, R0 = R4;\n"
"    R4 = R1 * R4 (SSI);\n"
"    R1 = R4 - R2;\n"
"    JUMP (M14, I12) (DB), R1 = R1 + R1;\n"
"    R0 = R0 + CI;\n"
"    RFRAME;\n"
".Lsqrt_special:\n"
"    JUMP (M14, I12) (DB);\n"
"    F0 = RECIPS F4;\n"
"    RFRAME;\n"
#ifdef SHARC_RUNTIME_ROOT
"    .size __sharc_fsqrt, . - __sharc_fsqrt;\n"
#else
"    .size _sqrtf, . - _sqrtf;\n"
#endif
);
#define LIBM_SQRTF __sharc_libm_sqrtf_c
#else
#define LIBM_SQRTF sqrtf
#endif
#ifndef SHARC_RUNTIME_ROOT
// TRLC-LINKS: REQ-TC-062
float LIBM_SQRTF(float x)
{
    return __builtin_sqrtf(x);
}
#endif
