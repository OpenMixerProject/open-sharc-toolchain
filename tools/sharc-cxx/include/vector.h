// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#pragma once
// TRLC-LINKS: REQ-TC-1641
static inline void vecvaddf(const float *x, const float *y, float *out, int n) {
    for (int i = 0; i < n; ++i) out[i] = x[i] + y[i];
}
// TRLC-LINKS: REQ-TC-1641
static inline void vecvsubf(const float *x, const float *y, float *out, int n) {
    for (int i = 0; i < n; ++i) out[i] = x[i] - y[i];
}
// TRLC-LINKS: REQ-TC-1641
static inline void vecsmltf(const float *x, float gain, float *out, int n) {
    for (int i = 0; i < n; ++i) out[i] = x[i] * gain;
}
