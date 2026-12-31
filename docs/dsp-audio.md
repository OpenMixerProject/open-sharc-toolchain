# Neutral audio kernels

`<sharc_dsp.h>` declares the floating-point functions supplied by `dsp.c`.
These are independently expressed mathematical kernels, not an implementation
of another library's ABI. No external runtime or allocation is needed.
Compile and link `crates/libsharc-rt/src/dsp.c` explicitly alongside application
sources; the declarations alone do not automatically add this source to a link.

## Cascades

* `sharc_biquad_f(x,y,n,c,z,sections)` is the existing transposed direct form II
  cascade, with contiguous section-major `[b0,b1,b2,a1,a2]` taps and subtractive
  feedback. State is two transposed delays per section.
* `sharc_biquad_trans_pm_f(samples,c,z,n,sections)` is in-place and loads taps
  from **program memory**. Adjacent sections interleave their five taps; an odd
  final section has five contiguous taps. Each section's taps are
  `[b0,b1,b2,f1,f2]`, with **additive** feedback (`f1=-a1`, `f2=-a2`). State is
  contiguous `[z1,z2]` per section, not coefficient-style interleaving.
* `sharc_biquad_paired_pm_f(samples,c,z,n,sections)` uses the same taps and
  arithmetic, but keeps each pair's state in `[z1A,z1B,z2A,z2B]` order. An odd
  final section uses `[z1,z2]`. Use the same layout across calls.
* `sharc_biquad_df2_f(x,y,n,c,z,sections)` uses canonical direct form II:
  `w=x-a1*w1-a2*w2`, `y=b0*w+b1*w1+b2*w2`. Its contiguous taps use the same
  order/signs as `sharc_biquad_f`, but its state is `[w1,w2]`, **not** transposed
  state. It is not a drop-in ABI mapping for any other library.

All taps are normalized to denominator leading coefficient one. Initialize
state to zero for zero history; preserve it across blocks. State and taps must
not overlap audio or each other. Exact `x==y` aliasing is supported. Zero samples
access no storage; zero sections passes the signal through. Negative section
counts also pass through, but applications should provide nonnegative counts.
There is no clipping, denormal suppression, parameter smoothing or reset policy.

The cascade equations follow elementary z-transform algebra. The application
packing contract was checked against the project's public coefficient-setting
call sites; no vendor source, headers, tool output or reference gateway was used.

## Vectors and analysis

`sharc_vec_{add,sub,mul}_f(a,b,out,n)` performs elementwise binary arithmetic;
`sharc_vec_scale_f(a,gain,out,n)` multiplies by a scalar and
`sharc_vec_offset_f(a,offset,out,n)` adds one. Exact output/input aliasing is
supported, partial overlap is not; nonpositive lengths access nothing.

`sharc_window_hann_f(w,stride,n)` writes the symmetric window
`(1-cos(2*pi*k/(n-1)))/2` at `w[k*stride]`, leaving gaps untouched. The one-point
window is unity; nonpositive lengths or strides access nothing. This is not the
periodic-window convention. Trigonometry uses the existing local polynomials.

The existing `sharc_fft_twiddles(tw,n)` and `sharc_fft_f(data,n,tw)` implement an
unnormalized, negative-exponent complex FFT in natural order with interleaved
real/imaginary data. The size must be a power of two; the table has `n` floats.
Split-complex transforms, packed real transforms, magnitude modes and inverse
FFT API compatibility are **not** provided by these additions. Adapt those
call sites explicitly rather than aliasing incompatible signatures.

## Verification

`cargo test -p sharc-cc --test dsp_audio` exercises PM cascades of 0, 1, 2, 3,
and 5 sections against an independent direct-form-I model, including identical
outputs and final state for one block versus split blocks. It compiles for both
ADSP-21371 and ADSP-21489 at `-O2` and `-Os`. The other test covers aliased
odd-length vectors, strided Hann output, and a canonical DF-II impulse response.
`cargo test -p sharc-cc --test dsp_sim fir_biquad_fft_in_simulator` covers the
existing FIR, transposed cascade and FFT against host models.

These are correctness checks in the open simulator, not cycle budgets, hardware
verification, or evidence of bit-identical state with any external library.
