# sharc-cxx

This experimental driver builds a freestanding C++17 subset for the SHARC C backend.
It runs the unchanged X32 and WING effects callbacks with runtime effect
selection on the ADSP-21371 simulator. These are test images, not board firmware.

## Build and run

Use Clang and LLVM 23 from the same installation, including headers, shared
`libclang-cpp` and `libLLVM`, `llvm-config`, `llvm-link`, `llvm-dis` and `opt`.
Tested with Homebrew LLVM 23.1.6 on Apple silicon, with its `bin` first on PATH.
From the toolchain root, with `open-sharc-sim` beside it:

```sh
cargo build --release -p sharc-cc
cargo build --release --manifest-path ../open-sharc-sim/Cargo.toml --bin sharc-dbg
make -C tools/sharc-cxx CXX=clang++
python3 tools/sharc-cxx/tests/check.py ../../OpenAudioDSP
```

Pass all C++ translation units together so LLVM can merge duplicate template
instantiations and vtables. C sources and SHARC objects link separately. For example:

```sh
t=tools/sharc-cxx
$t/sharc-cxx -mcpu=adsp-2137x -O2 -I../../OpenAudioDSP/include \
    $t/tests/lifetime.cpp $t/tests/caller.c $t/tests/arena.c -o lifetime.elf
```

`-c` emits one combined object, `-S` emits assembly. `--emit-llvm` and `--emit-c`
print intermediate representations. Only use `-fwhole-program` when the C++
entry is `main` and C does not call back into C++: it internalizes other symbols
and specializes constant factory choices. The default tests use this mode for
fixed Phase 90 callbacks, a one-slot arena and empty headers for unused ADI
includes. Supply `malloc` and `free` for `new (std::nothrow)` and `delete`.

For the full factory, pass the SHARC libc allocator source (4096-word heap)
and an SDRAM-capable debugger. Neither dependency is in the original paired
checkout. For example, with the parallel development worktrees:

```sh
python3 tools/sharc-cxx/tests/check.py ../../OpenAudioDSP \
    ../../2137x-work/open-sharc-toolchain/crates/libsharc-rt/src/libc/alloc.c \
    ../../2137x-work/open-sharc-sim/target/release/sharc-dbg
```

This builds the WING `build.py` FX list (including 32 C kernels) for both
boards at `-Os` without `-fwhole-program`. The harness enables SDRAM before
BSS initialization and places overflow data at normal address `0x580000`
and overflow code at PM address `0x3c0000`, above the WING delay buffers.

## What the tests establish

`check.py` compiles the individual X32 effects sources and WING strip callbacks.
It runs a C caller with virtual destruction and template specialization, reversed
multipart delivery with allocation failure, and a mixed C/C++ stereo Phase 90.
The mixed-language word test checks absolute indexing, global and stack alignment,
predefined size macros, and the linked sections of a function and a buffer.
The two board harnesses run unchanged audio callbacks with simulated buffers,
checking all 32 wet Phase 90 samples within one integer unit. They do not run board I/O.

The full tests read volatile selections: Phase 90, Overdrive, then empty.
They also check all 32 Overdrive samples against a soft clip and high-pass
recurrence (error below 8 units). A 4094-word allocation must fail with a
live slot and succeed after both virtual deletes. Map usage excludes vectors
and stack. External code here is a simulator fixture: X32 MS1 is data-only,
so the complete image cannot run there without an overlay strategy.

| Image | Internal / external code (48-bit words) | Internal DM / PM / external data (32-bit words) |
| --- | ---: | ---: |
| X32 | 5202 / 51114 | 6851 / 2884 / 0 |
| WING | 5202 / 50478 | 2662 / 516 / 5695 |

The X32 factory sweep runs each of 41 selectable IDs in a fresh image. It
uses 48 kHz OpenMixerControl packets, asymmetric stereo input and 4 to 1500
blocks per ID. `rack-vectors.txt` stores three lines per case: ID and block
count, length-prefixed hex packet words (empty for IDs 8 and 9), then transfer
ID and the last block of PCM32 samples in channel order. The reference is
the same `sweep.cpp` built on Linux with `HOST_REFERENCE`, the OpenAudioDSP
host stubs and native effects (`g++ -O2 -ffp-contract=off -fno-strict-aliasing`).
The host runner takes ID, block count and a binary file of little-endian
packet words. Matrix checks six output channels; the others check two.

36 cases matched exactly. Maximum absolute differences in PCM32 units:
Dimension D 704, Vocal 8, Resonance 384, Leslie 3808 and Phase 90 64. The
test allows 2 ppm of full scale for Dimension D and Leslie and two 24-bit
steps elsewhere. These are selected blocks, not exhaustive parameter tests.
40 cases ran with the real allocator. SDD-3000 alone contains 4096 timestamp
words, more than the 4094-word payload. The test checks nothrow failure first,
then runs that case in a separate 4608-word arena. This limit applies to the
non-overlay fixture. `X32_DSP2_OVERLAYS` moves the timestamps into slot SDRAM.

The short tests also run the X32 DSP2 SPI parser and compile `fx_overlay.cpp`
with `X32_DSP2_OVERLAYS`. WING `audio_test.cpp` uses the real mixer sources
with the host `filter.h` static-gain substitute, not the ADI biquad library.
Board startup and communication still need `platform_include.h` and X32's
`heap_space_unused` support.

## Simulator timing

The short suite reads EMUCLK with `ticks.c` around the second virtual `process()`
call or WING `wingAudioProcess` callback, 16 frames per channel at `-O2`.
These are ADSP-21371 simulator estimates for internal memory, not hardware
measurements. Image sizes exclude vectors and stack.

| Test | Cycles | Code (48-bit words) | DM / PM data (32-bit words) |
| --- | ---: | ---: | ---: |
| Phase 90 | 5313 | 3007 | 318 / 0 |
| Gain | 287 | 2914 | 411 / 0 |
| WING bypass / Overdrive | 1035 / 12072 | 5016 | 2209 / 512 |

The WING test uses a one-effect factory and `-fno-unroll-loops` to fit internal
PM. Its Overdrive settings give `powf` a unit exponent. Other settings may cost
more. All 32 gain and wet Overdrive samples matched exactly. Phase 90 differed
from native C/C++ by at most 122 PCM32 units (mean absolute error 36.19).
Run `python3 tools/sharc-cxx/tests/native-reference.py ../../OpenAudioDSP`
to regenerate the Phase 90 and Overdrive samples with the host compiler.

## Limits

Clang uses a 32-bit i386 carrier layout. The plugin widens bool and short and
selects single precision for double and long double. Source size expressions
and LLVM byte offsets are converted to SHARC words at different stages. Numeric
`alignas` and GNU `aligned` arguments count words. The driver preserves explicit
function and object sections. `pm` globals use the PM section; indirect pointers
do not retain bank qualifiers. Cast absolute integer addresses inside functions:
static pointer initializers that need dynamic initialization are unsupported.
Use `extern "C"` and scalar or pointer parameters for the C boundary. This
does not provide binary interoperability with CCES C++ objects.

There is no hosted standard library, exception handling, RTTI, dynamic global
initialization, or general support for multiple inheritance, aggregate calls,
varargs or arbitrary 64-bit operations. The plugin rejects pointer differences,
constant pointer-to-integer casts, sub-word strings and sub-word size queries
such as `sizeof(Empty)`. Runtime casts return word addresses. Lowering checks
word alignment of offsets and memory lengths. The driver reserves `wchar_t`
and 32-bit `_BitInt` types to distinguish character overloads. Parenthesize
complex `sizeof` operands: the source conversion only handles simple expressions
without parentheses. Vendor pragmas and DSP library coverage are incomplete.
ADSP-21489 and hardware execution remain unverified.
