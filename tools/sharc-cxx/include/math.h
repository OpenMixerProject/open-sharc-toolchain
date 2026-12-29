// SPDX-License-Identifier: MIT
#pragma once
#define M_PI 3.14159265358979323846
#ifdef __cplusplus
extern "C" {
#else
#define fminf __builtin_fmin
#define fmaxf __builtin_fmax
#define fabsf __builtin_fabsf
#define sqrtf __builtin_sqrtf
#endif
float fabsf(float), sqrtf(float), expf(float), logf(float), log10f(float), log2f(float);
float sinf(float), cosf(float), tanf(float), tanhf(float), floorf(float), ceilf(float);
float powf(float, float), fminf(float, float), fmaxf(float, float), fmodf(float, float);
#ifdef __cplusplus
}
#endif
#define sin sinf
#define cos cosf
#define sqrt sqrtf
#define exp expf
#define log logf
#define fabs fabsf
