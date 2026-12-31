// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#pragma once
#define M_PI 3.14159265358979323846
#ifdef __cplusplus
extern "C" {
// SHARC libm has no errno or floating-point exception flags. A call cannot
// modify the caller's filter state, even with strict floating-point math.
#define __SHARC_MATH_CONST __attribute__((const))
#else
#define __SHARC_MATH_CONST
#define fminf __builtin_fmin
#define fmaxf __builtin_fmax
#define fabsf __builtin_fabsf
#define sqrtf __builtin_sqrtf
#endif
__SHARC_MATH_CONST float fabsf(float), sqrtf(float), expf(float), logf(float), log10f(float), log2f(float);
__SHARC_MATH_CONST float sinf(float), cosf(float), tanf(float), tanhf(float), floorf(float), ceilf(float);
__SHARC_MATH_CONST float powf(float, float), fminf(float, float), fmaxf(float, float), fmodf(float, float);
#undef __SHARC_MATH_CONST
#ifdef __cplusplus
}
#endif
#define sin sinf
#define cos cosf
#define sqrt sqrtf
#define exp expf
#define log logf
#define fabs fabsf
