// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* fabsf, copysignf (C11 7.12.7.2, 7.12.11.1). Exact; the sign bit only. */
#include "libm.h"

#ifdef __SHARC__
/* Clear the raw sign bit, including on subnormal and NaN encodings. */
asm(
"    .global _fabsf;\n"
"    .type _fabsf, @function;\n"
"_fabsf:\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    R0 = BCLR R4 BY 31;\n"
"    RFRAME;\n"
"    .size _fabsf, . - _fabsf;\n"
);
#define LIBM_FABSF __sharc_libm_fabsf_c
#else
#define LIBM_FABSF fabsf
#endif
// TRLC-LINKS: REQ-TC-062
float LIBM_FABSF(float x)
{
    return libm_asfloat(libm_asuint(x) & 0x7fffffffu);
}

// TRLC-LINKS: REQ-TC-062
float copysignf(float x, float y)
{
    return libm_asfloat((libm_asuint(x) & 0x7fffffffu) | (libm_asuint(y) & 0x80000000u));
}
