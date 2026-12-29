// SPDX-License-Identifier: MIT
#pragma once
static inline void vecvaddf(const float *x, const float *y, float *out, int n) {
    for (int i = 0; i < n; ++i) out[i] = x[i] + y[i];
}
static inline void vecvsubf(const float *x, const float *y, float *out, int n) {
    for (int i = 0; i < n; ++i) out[i] = x[i] - y[i];
}
static inline void vecsmltf(const float *x, float gain, float *out, int n) {
    for (int i = 0; i < n; ++i) out[i] = x[i] * gain;
}
