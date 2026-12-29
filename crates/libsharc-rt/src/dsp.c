// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* libsharc-rt DSP kernels in portable C for sharc-cc (CHAR_BIT = 32: every element below
 * is one 32-bit word). Fixed-point kernels accumulate in the 80-bit multiplier register
 * (PGR 3-14) through the __builtin_mac family; float kernels use SHARC single precision. */

#include <stdfix.h>

// TRLC-LINKS: REQ-TC-061
/* Elementary vector algebra; exact input/output aliasing is supported, partial overlap
 * is not. Nonpositive lengths access no storage. No restrict: mixer calls are in place. */
void sharc_vec_add_f(const float *a, const float *b, float *out, int n)
{
    int i;
    for (i = 0; i < n; ++i) out[i] = a[i] + b[i];
}

// TRLC-LINKS: REQ-TC-061
void sharc_vec_sub_f(const float *a, const float *b, float *out, int n)
{
    int i;
    for (i = 0; i < n; ++i) out[i] = a[i] - b[i];
}

// TRLC-LINKS: REQ-TC-061
void sharc_vec_mul_f(const float *a, const float *b, float *out, int n)
{
    int i;
    for (i = 0; i < n; ++i) out[i] = a[i] * b[i];
}

// TRLC-LINKS: REQ-TC-061
void sharc_vec_scale_f(const float *a, float gain, float *out, int n)
{
    int i;
    for (i = 0; i < n; ++i) out[i] = a[i] * gain;
}

// TRLC-LINKS: REQ-TC-061
void sharc_vec_offset_f(const float *a, float offset, float *out, int n)
{
    int i;
    for (i = 0; i < n; ++i) out[i] = a[i] + offset;
}

/* Transposed direct form II with additive feedback and paired-section PM taps:
 * [b0(s), b0(s+1), b1(s), b1(s+1), b2(s), b2(s+1), f1(s), f1(s+1),
 * f2(s), f2(s+1)]. An unpaired final section is contiguous [b0,b1,b2,f1,f2].
 * State is [z1,z2] per section; f1=-a1, f2=-a2. Derived from the difference
 * equation y=b0*x+z1, z1'=b1*x+f1*y+z2, z2'=b2*x+f2*y.
 * The original sharc_biquad_f below intentionally retains its different API. */
// TRLC-LINKS: REQ-TC-061
void sharc_biquad_trans_pm_f(float *samples, const float __pm *coef,
                            float *state, int n, int sections)
{
    int i, s;
    if (n <= 0) return;
    /* Run one section per pass so the delays and taps stay in registers. */
    for (s = 0; s < sections; ++s) {
        int stride = (s & 1) == 0 && s == sections - 1 ? 1 : 2;
        const float __pm *c = coef + (s / 2) * 10 + (s & 1);
        float b0 = c[0], b1 = c[stride], b2 = c[2 * stride];
        float f1 = c[3 * stride], f2 = c[4 * stride];
        float z1 = state[2 * s], z2 = state[2 * s + 1];
        for (i = 0; i < n; ++i) {
            float v = samples[i];
            float out = b0 * v + z1;
            z1 = b1 * v + f1 * out + z2;
            z2 = b2 * v + f2 * out;
            samples[i] = out;
        }
        state[2 * s] = z1;
        state[2 * s + 1] = z2;
    }
}

/* Canonical direct form II, section-major [b0,b1,b2,a1,a2], DM taps and
 * [w(n-1),w(n-2)] state. Coefficients are normalized to a0=1. */
// TRLC-LINKS: REQ-TC-061
void sharc_biquad_df2_f(const float *x, float *y, int n, const float *coef,
                        float *state, int sections)
{
    int i, s;
    for (i = 0; i < n; ++i) {
        float v = x[i];
        for (s = 0; s < sections; ++s) {
            const float *c = coef + 5 * s;
            float *z = state + 2 * s;
            float w = v - c[3] * z[0] - c[4] * z[1];
            v = c[0] * w + c[1] * z[0] + c[2] * z[1];
            z[1] = z[0];
            z[0] = w;
        }
        y[i] = v;
    }
}

/* Block FIR in 1.31 fract. `state` holds the last taps-1 inputs (oldest first) and is
 * updated, so consecutive blocks filter a continuous stream:
 *   y[n] = sat( sum_{k=0}^{taps-1} h[k] * x[n-k] )
 * with exact 80-bit accumulation and one saturation/truncation per output. */
// TRLC-LINKS: REQ-TC-061
__attribute__((hot)) void sharc_fir_fr(const fract *x, fract *y, int n, const fract *h, int taps, fract *state)
{
    int i, k;
    for (i = 0; i < n; i++) {
        accum a = 0.0k;
        /* taps that reach back into x, then the ones that reach into the saved state:
         * two branch-free inner loops (hardware DO loops with stepped pointers) */
        int kx = i + 1 < taps ? i + 1 : taps;
        for (k = 0; k < kx; k++)
            a = __builtin_mac(a, h[k], x[i - k]);
        for (k = kx; k < taps; k++)
            a = __builtin_mac(a, h[k], state[taps - 1 + i - k]);
        y[i] = __builtin_acc_sat_fract(a);
    }
    /* keep the last taps-1 inputs */
    for (k = 0; k < taps - 1; k++) {
        int j = n - (taps - 1) + k;
        state[k] = j >= 0 ? x[j] : state[k + n];
    }
}

/* Cascade of biquads, transposed direct form II, float. Per section `coef` holds b0, b1,
 * b2, a1, a2 (y = b0 x + s1; s1 = b1 x - a1 y + s2; s2 = b2 x - a2 y) and `state` s1, s2. */
// TRLC-LINKS: REQ-TC-061
__attribute__((hot)) void sharc_biquad_f(const float *x, float *y, int n, const float *coef, float *state, int sections)
{
    int i, s;
    for (i = 0; i < n; i++) {
        float v = x[i];
        for (s = 0; s < sections; s++) {
            const float *c = coef + 5 * s;
            float *st = state + 2 * s;
            float out = c[0] * v + st[0];
            st[0] = c[1] * v - c[3] * out + st[1];
            st[1] = c[2] * v - c[4] * out;
            v = out;
        }
        y[i] = v;
    }
}

/* Twiddle table for sharc_fft_f: tw[2k] = cos(2 pi k / n), tw[2k+1] = -sin(2 pi k / n),
 * k < n/2, by rotation from an exact starting point with periodic re-anchoring at the
 * octants is not needed for the sizes used here: a direct Taylor series per entry. */
// TRLC-LINKS: REQ-TC-061
static float sin_taylor(float x)
{
    /* |x| <= pi/4 after range reduction by the caller */
    float x2 = x * x;
    return x * (1.0f - x2 * (1.0f / 6 - x2 * (1.0f / 120 - x2 * (1.0f / 5040 - x2 * (1.0f / 362880)))));
}

// TRLC-LINKS: REQ-TC-061
static float cos_taylor(float x)
{
    float x2 = x * x;
    return 1.0f - x2 * (0.5f - x2 * (1.0f / 24 - x2 * (1.0f / 720 - x2 * (1.0f / 40320 - x2 * (1.0f / 3628800)))));
}

// TRLC-LINKS: REQ-TC-061
void sharc_fft_twiddles(float *tw, int n)
{
    int k;
    const float pi = 3.14159265358979f;
    for (k = 0; k < n / 2; k++) {
        /* angle = 2 pi k / n in [0, pi): reduce to octants */
        int oct = (8 * k) / n;          /* 0..3 */
        float r = 2 * pi * (float)k / (float)n - (float)oct * (pi / 4);
        float c, s;
        float cr = cos_taylor(r), sr = sin_taylor(r);
        float h = 0.70710678118654752f;
        switch (oct) {
        case 0: c = cr; s = sr; break;
        case 1: c = h * (cr - sr); s = h * (cr + sr); break;
        case 2: c = -sr; s = cr; break;
        default: c = -h * (cr + sr); s = h * (cr - sr); break;
        }
        tw[2 * k] = c;
        tw[2 * k + 1] = -s;
    }
}

/* Symmetric Hann window: w[k*stride]=(1-cos(2*pi*k/(n-1)))/2. The single
 * sample convention is unity. Nonpositive n/stride leaves storage unchanged. */
// TRLC-LINKS: REQ-TC-061
void sharc_window_hann_f(float *w, int stride, int n)
{
    int k;
    const float pi = 3.14159265358979f;
    if (stride <= 0 || n <= 0) return;
    if (n == 1) { w[0] = 1.0f; return; }
    for (k = 0; k < n; ++k) {
        int j = k < n - 1 - k ? k : n - 1 - k;
        float a = 2.0f * pi * (float)j / (float)(n - 1);
        float c;
        if (a <= pi / 4) c = cos_taylor(a);
        else if (a <= 3 * pi / 4) c = -sin_taylor(a - pi / 2);
        else c = -cos_taylor(pi - a);
        w[k * stride] = 0.5f - 0.5f * c;
    }
}

/* In-place radix-2 decimation-in-time complex FFT of n points (n a power of two),
 * interleaved re/im, with a table from sharc_fft_twiddles(tw, n). */
// TRLC-LINKS: REQ-TC-061
__attribute__((hot)) void sharc_fft_f(float *d, int n, const float *tw)
{
    int i, j, k, len;
    /* bit reversal */
    for (i = 1, j = 0; i < n; i++) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1)
            j ^= bit;
        j ^= bit;
        if (i < j) {
            float tr = d[2 * i], ti = d[2 * i + 1];
            d[2 * i] = d[2 * j];
            d[2 * i + 1] = d[2 * j + 1];
            d[2 * j] = tr;
            d[2 * j + 1] = ti;
        }
    }
    for (len = 2; len <= n; len <<= 1) {
        int half = len >> 1, step = n / len;
        for (i = 0; i < n; i += len) {
            for (k = 0; k < half; k++) {
                float wr = tw[2 * k * step], wi = tw[2 * k * step + 1];
                float *a = d + 2 * (i + k), *b = d + 2 * (i + k + half);
                float xr = b[0] * wr - b[1] * wi;
                float xi = b[0] * wi + b[1] * wr;
                b[0] = a[0] - xr;
                b[1] = a[1] - xi;
                a[0] = a[0] + xr;
                a[1] = a[1] + xi;
            }
        }
    }
}
