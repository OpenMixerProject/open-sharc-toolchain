// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* C11 7.12.10. Divide significands before flushing: even when the remainder is
 * subnormal its bits still decide whether to round the quotient up. */
#include "libm.h"

// TRLC-LINKS: REQ-TC-062
static inline float pack_rem(unsigned sx, unsigned mx, int ex)
{
    if (mx == 0)
        return libm_asfloat(sx);
    while (mx < 0x00800000u) {
        mx <<= 1;
        ex--;
    }
    if (ex <= 0)
        return libm_asfloat(sx); /* below 2^-126: flushed */
    return libm_asfloat(sx | ((unsigned)ex << 23) | (mx & 0x007fffffu));
}

#ifdef __SHARC__
/* Align |y| to |x| and descend one binade per step. When we subtract,
 * |y| <= r < 2|y|, so the difference is exact. A flushed difference is
 * already smaller than the final divisor. Exponent arithmetic avoids
 * overflowing when aligning a large divisor or halving below FLT_MIN. */
asm(
"    .global _fmodf;\n"
"    .type _fmodf, @function;\n"
"_fmodf:\n"
"    R1 = BCLR R8 BY 31;\n"
"    R2 = 0x7f800000;\n"
"    COMPU(R1, R2);\n"
"    IF GT JUMP ___sharc_libm_fmodf_c;\n"
"    F0 = ABS F4;\n"
"    COMPU(R0, R2);\n"
"    IF GE JUMP ___sharc_libm_fmodf_c;\n"
"    I12 = DM(-1, I6);\n"
"    COMP(F0, F1);\n"
"    IF LT JUMP .Lfmod_return;\n"
"    R2 = LOGB F1;\n"
"    IF AV JUMP ___sharc_libm_fmodf_c;\n"
"    R8 = LOGB F0;\n"
"    R2 = R8 - R2;\n"
"    F1 = SCALB F1 BY R2;\n"
"    R2 = R2 + 1;\n"
"    R8 = 0x00800000;\n"
"    LCNTR = R2, DO .Lfmod_step UNTIL LCE;\n"
"    COMP(F0, F1);\n"
"    IF GE F0 = F0 - F1;\n"
".Lfmod_step:\n"
"    R1 = R1 - R8;\n"
".Lfmod_return:\n"
"    JUMP (M14, I12) (DB);\n"
"    F0 = F0 COPYSIGN F4;\n"
"    RFRAME;\n"
"    .size _fmodf, . - _fmodf;\n"
);
#define LIBM_FMODF __sharc_libm_fmodf_c
#else
#define LIBM_FMODF fmodf
#endif
/* Keep the truncating loop free of quotient tracking (libm_sim cycle budget). */
// TRLC-LINKS: REQ-TC-062
float LIBM_FMODF(float x, float y)
{
    unsigned ux = libm_asuint(x), uy = libm_asuint(y);
    unsigned sx = ux & 0x80000000u;
    unsigned ax = ux & 0x7fffffffu, ay = uy & 0x7fffffffu;
    if (ax < 0x00800000u)
        ax = 0;
    if (ay < 0x00800000u)
        ay = 0;
    if (ax >= 0x7f800000u || ay == 0 || ay > 0x7f800000u)
        return (x * y) / (x * y); /* NaN */
    if (ax < ay)
        return libm_asfloat(sx | ax); /* includes x = 0 */
    int ex = (int)(ax >> 23), ey = (int)(ay >> 23);
    unsigned mx = (ax & 0x007fffffu) | 0x00800000u;
    unsigned my = (ay & 0x007fffffu) | 0x00800000u;
    for (; ex > ey; ex--) {
        if (mx >= my)
            mx -= my;
        mx <<= 1;
    }
    if (mx >= my)
        mx -= my;
    return pack_rem(sx, mx, ex);
}

// TRLC-LINKS: REQ-TC-062
float remquof(float x, float y, int *quo)
{
    unsigned ux = libm_asuint(x), uy = libm_asuint(y);
    unsigned sx = ux & 0x80000000u;
    unsigned ax = ux & 0x7fffffffu, ay = uy & 0x7fffffffu;
    unsigned q = 0;
    int neg = (ux ^ uy) >> 31;
    *quo = 0;
    if (ax < 0x00800000u)
        ax = 0;
    if (ay < 0x00800000u)
        ay = 0;
    if (ax >= 0x7f800000u || ay == 0 || ay > 0x7f800000u)
        return (x * y) / (x * y); /* NaN */
    if (ax < ay) {
        /* For a normal y, subtracting one exponent unit gives |y|/2.
         * For the smallest binade there is no smaller positive normal below half. */
        if (ax && ay < 0x7f800000u && ax > ay - 0x00800000u) {
            *quo = neg ? -1 : 1;
            float d = libm_asfloat(ay) - libm_asfloat(ax);
            return libm_asfloat(libm_asuint(d) ^ sx ^ 0x80000000u);
        }
        return libm_asfloat(sx | ax); /* includes x = 0 */
    }
    int ex = (int)(ax >> 23), ey = (int)(ay >> 23);
    unsigned mx = (ax & 0x007fffffu) | 0x00800000u;
    unsigned my = (ay & 0x007fffffu) | 0x00800000u;
    for (;; ex--) {
        q = (q << 1) | (mx >= my);
        if (mx >= my)
            mx -= my;
        if (ex == ey)
            break;
        mx <<= 1;
    }
    if (mx * 2 > my || (mx * 2 == my && (q & 1))) {
        mx = my - mx;
        ++q;
        sx ^= 0x80000000u;
    }
    q &= 0x7fffffffu;
    *quo = neg ? -(int)q : (int)q;
    return pack_rem(sx, mx, ex);
}

// TRLC-LINKS: REQ-TC-062
float remainderf(float x, float y)
{
    int q;
    return remquof(x, y, &q);
}
