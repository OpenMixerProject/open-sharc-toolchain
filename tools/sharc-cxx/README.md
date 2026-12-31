# sharc-cxx

This experimental driver builds a freestanding C++17 subset for the SHARC C backend.
It runs the unchanged X32 and WING effects callbacks with runtime effect
selection on the ADSP-21371 simulator. These are test images, not board firmware.

## Build and run

Use Clang and LLVM 23 from the same installation, including headers, shared
`libclang-cpp` and `libLLVM`, `llvm-config`, `llvm-link`, `llvm-dis` and `opt`.
Tested with Homebrew LLVM 23.1.6 on Apple silicon, with its `bin` first on PATH.
The rack tests require an OpenAudioDSP checkout with `src/effects/fxFactory.cpp`,
`fxKernel.h` and the WING runtime API. The routing-only WING implementation
does not provide those interfaces.
From the toolchain root, with `open-sharc-sim` beside it:

```sh
cargo build --release -p sharc-cc
cargo build --release --manifest-path ../open-sharc-sim/Cargo.toml --bin sharc-dbg
make -C tools/sharc-cxx CXX=clang++
python3 tools/sharc-cxx/tests/check.py
```

The standalone tests cover word addressing, interrupts, cycle reads, streams and
object lifetimes. Pass the rack checkout as an argument to run the application tests.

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
fixed Overdrive callbacks, a one-slot arena and empty headers for unused ADI
includes. Supply `malloc` and `free` for `new (std::nothrow)` and `delete`.

For the full factory, pass the SHARC libc allocator source (4096-word heap)
and an SDRAM-capable debugger. Neither dependency is in the original paired
checkout. For example, with the parallel development worktrees:

```sh
python3 tools/sharc-cxx/tests/check.py ../../OpenAudioDSP \
    ../../2137x-work/open-sharc-toolchain/crates/libsharc-rt/src/libc/alloc.c \
    ../../2137x-work/open-sharc-sim/target/release/sharc-dbg
```

This builds the WING `build.py` FX list for both
boards at `-Os` without `-fwhole-program`. The harness enables SDRAM before
BSS initialization and places overflow data at normal address `0x580000`
and overflow code at PM address `0x3c0000`, above the WING delay buffers.

## What the tests establish

`check.py` compiles the individual X32 effects sources and WING strip callbacks.
It runs a C caller with virtual destruction and template specialization and
tests reversed multipart delivery and allocation failure with a stereo gain.
The mixed-language word test checks absolute indexing, global and stack alignment,
predefined size macros, and the linked sections of a function and a buffer.
Both board harnesses use simulated buffers, not board I/O. They check all 32
Overdrive samples against a soft clip and high-pass recurrence (error below
8 units). The full tests select the transient shaper, verify its startup
pass-through, switch to Overdrive and then clear the slot. A 4094-word
allocation must fail with a live slot and succeed after both virtual deletes.
External code here is a simulator fixture: X32 MS1 is data-only, so the
complete image cannot run there without an overlay strategy.

The X32 factory sweep runs IDs 1 through 9 in separate images. It
uses 48 kHz OpenMixerControl packets, asymmetric stereo input and 4 to 500
blocks per ID. `rack-vectors.txt` stores three lines per case: ID and block
count, length-prefixed hex packet words (empty for IDs 8 and 9), then transfer
ID and the last block of PCM32 samples in channel order. The reference is
the same `sweep.cpp` built on Linux with `HOST_REFERENCE`, the OpenAudioDSP
host stubs and native effects (`g++ -O2 -ffp-contract=off -fno-strict-aliasing`).
The host runner takes ID, block count and a binary file of little-endian
packet words. Matrix checks six output channels; the others check two.

The sweep allows two 24-bit steps of error per sample. These are selected
blocks, not exhaustive parameter tests.

The short tests also run the X32 DSP2 SPI parser and compile `fx_overlay.cpp`
with `X32_DSP2_OVERLAYS`. WING `audio_test.cpp` uses the real mixer sources
with the host `filter.h` static-gain substitute, not the ADI biquad library.
Board startup still needs `platform_include.h`. With the default runtime,
`<stdlib.h>` exposes `rand`, `srand` and `heap_space_unused(0)` to C++.
The heap query reports free 32-bit words in the runtime allocator only.

## Simulator timing

The short suite reads EMUCLK with `ticks.c` around the second virtual `process()`
call or WING `wingAudioProcess` callback, 16 frames per channel at `-O2`.
These are ADSP-21371 simulator estimates for internal memory, not hardware
measurements. Image sizes exclude vectors and stack.

| Test | Cycles | Code (48-bit words) | DM / PM data (32-bit words) |
| --- | ---: | ---: | ---: |
| Gain | 287 | 2914 | 411 / 0 |
| WING bypass / Overdrive | 1035 / 12072 | 5016 | 2209 / 512 |

The WING test uses a one-effect factory and `-fno-unroll-loops` to fit internal
PM. Its Overdrive settings give `powf` a unit exponent. Other settings may cost
more. All 32 gain and wet Overdrive samples matched exactly.
Run `python3 tools/sharc-cxx/tests/native-reference.py ../../OpenAudioDSP`
to regenerate the Overdrive samples with the host compiler.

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
varargs or arbitrary 64-bit operations. Pointer subtraction requires a whole-word
element stride and returns a signed element count. The plugin rejects
sub-word strings and sub-word size queries
such as `sizeof(Empty)`. Runtime casts return word addresses. Lowering checks
word alignment of offsets and memory lengths. The driver reserves `wchar_t`
and 32-bit `_BitInt` types to distinguish character overloads. Parenthesize
complex `sizeof` operands: the source conversion only handles simple expressions
without parentheses. The driver recognizes `#pragma section`, `#pragma interrupt_complete`,
inline `nop` and single-register `EMUCLK` reads. Other inline assembly is unsupported.
ADSP-21489 and hardware execution remain unverified.
