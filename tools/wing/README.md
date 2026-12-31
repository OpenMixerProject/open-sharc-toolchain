# Open 21489 serial-port and DAI routing subset

Resume the four-image build with `python3 tools/wing/build.py /path/to/OpenAudioDSP /tmp/wing`
after building the release tools and C++ frontend. The pinned firmware is bypass-only.
All four loader streams were generated and parsed. Boot and interrupt validation of
these images is still pending; do not treat them as hardware-tested.

`sharc21489_io.h` is an MIT-licensed, header-only interface with neutral
names. It has no SDK includes, application pin map, startup code, or simulated
peripheral implementation. It covers the eight serial ports' control,
multichannel control, slot selection, companding selection and chain-pointer
addresses, plus these DAI connections:

- Physical pin to serial clock, frame sync, or receive data.
- Serial transmit data to physical pin.
- Constant pin drive enable or disable.

These are real volatile, word-addressed register accesses, not placeholder
functions. This is a deliberately bounded subset, not a replacement for a
complete processor header. It does not configure PLL, external memory, or
board timing. It does not provide a DMA engine or an interrupt driver.

## Provenance

The only source for the register facts is the public [ADSP-214xx Hardware
Reference, revision 1.1, April 2013](https://www.analog.com/media/en/dsp-documentation/processor-manuals/ADSP-214xx_hwr_rev1.1.pdf),
which includes the 2148x family. No vendor tools, SDK headers, object files,
or SDK-derived compatibility code were consulted or added. Comments cite
the printed manual pages next to every group of definitions:

| Facts | HWR pages |
| --- | --- |
| Serial control and chaining register addresses | B-4 through B-11 |
| Word length, frame requirement, DMA/chaining, direction | A-159 through A-165, table A-84 |
| Multichannel enable, delay and slot count | A-169 through A-170, table A-86 |
| Internal chain-pointer address mask | 3-13, table 3-12 |
| Routing register addresses | B-14 through B-15 |
| Clock destinations and pin source codes | A-124 through A-128 |
| Receive-data destinations | A-129 through A-134 |
| Frame-sync destinations | A-135 through A-138 |
| Transmit-data source codes and physical pin fields | A-139 through A-143 |
| Pin enable source codes and fields | A-147 through A-150 |

Figure A-86's parenthetical label for the third enable field says 23–18,
but its actual bracket spans bits 17–12; bits 23–18 belong to the fourth
field. The implementation follows the bit-grid/brackets. This was checked
on the rendered page, not inferred from extracted text. Figure A-87 has
the same label problem. SPORT6's first slot-selection word is 0x4805
(B-10), not 0x4807, which is its third word. No unverified fields or routes
are supplied.

## Interface contract

Ports are numbered 0–7, channels 0 (A) or 1 (B), physical pins 1–20 and
selection words 0–3. Callers must provide valid, side-effect-free arguments.
Word length is 3–32 in multichannel mode, slot count is 1–128 and frame
delay is 0–15. The generic field updater is for the documented 5-, 6- and
7-bit fields, with `shift + width <= 32`; it masks the source into that
field and preserves every other bit. Calls must be serialized against other
writers; the read-modify-write is not atomic.

The route helpers do not invert pin polarity or reset unrelated fields.
In particular the polarity bits for pins 19/20 are preserved. Establish
the intended polarity separately if the initial state is not reset state.
The manual specifies 2–3 peripheral-clock cycles of routing effect latency
(10-33), in addition to core write latency. Callers must keep clocks/frame
sync quiescent during configuration and respect that latency before use.
These helpers do not claim to implement a hardware synchronization barrier.

## Build and narrowly test

Use existing release binaries in this worktree and the sibling simulator:

```sh
bash tools/wing/check.sh /absolute/path/outside/repository/io-tests
```

Optional second/third arguments select the `sharc-cc` and `sharc-dbg`
executables. The output directory must be outside this repository. The
script compiles/runs a C11 host test with warnings as errors, then compiles
the same test with `-mcpu=adsp-21489 -O2` and runs it on that simulator
target. It requires an idle finish and return value zero. Output includes
the target ELF, linker map, compiler log and debugger log.

The tests check numeric addresses, boundary ports/channels, control masks,
and exhaustive field-source/mask combinations on ordinary local words.
They do **not** pretend those words are a peripheral model.

For a firmware integration, include this header from an application-side
adapter and pass `-I/path/to/tools/wing` to the C compiler. Keep application
compatibility names, pin assignments and generated source adaptations
outside this repository. Build C and C++ translation units separately with
the same 21489 target and link with that target's runtime and memory map.
For example, the offline WING probe uses a generated RX-width and TX-width
copy of its ring constructor because the C frontend does not support VLA
parameters. It changes only array strides and the two call names; it does
not replace DMA or routing operations with no-ops.

The stand-alone debugger's default bus has no attached SPORT/SRU devices:
IOP writes are discarded and reads return zero. It can establish control
flow to an armed flag and inspect the constructed descriptors in internal
RAM, but cannot validate configuration readback, chain fetching, clock
edges, frame alignment, DMA deadlines or physical audio. Do not treat
reaching an application flag as hardware qualification or permission to
enable console returns. No loader or hardware programming is performed by
this procedure.

## SPI/DPI subset

`sharc21489_spi.h` adds neutral names for the first SPI controller's control,
flags, status, transmit, receive and DMA-control addresses (HWR B-12), and
DPI input/output/drive muxes and pin status (B-15). The supported control
bits are select-input enable, MSB-first and controller enable
(A-222 through A-224, table A-115), transmit/receive full status
(A-232, table A-118), and select-output enable (A-233, table A-119).
The latter is documented for master use; exposing its encoding is not a
recommendation to set it in slave mode.

Input sources follow table A-112 (A-209); input fields follow figure A-119
(A-210). That figure's device-select label says 14–11 but its bracket and
grid span 14–10; the implementation uses that five-bit field. Output data
source 0x15 is table A-113 (A-214); output fields are figure A-125 (A-216).
Drive disable/enable/data-out-enable sources are table A-114 (A-218), with
fields in figures A-128 through A-130 (A-219 through A-220). Physical DPI
pins must be 1–14. All routing operations use the same serialized,
preserving RMW contract as the DAI subset, not a peripheral simulation.

The check script also runs `test_spi.c` on the host and in exact-mode
21489 simulation. These tests verify encodings, field placement and
preservation only. The debugger's unattached bus cannot verify SPI
selection, receive/transmit handshakes, pin levels or runtime requests.

## Fitting a larger mixer image in internal SRAM

Use a project copy of `crates/sharc-ld/mem/adsp21489.mem` with `-T`. For
images with no `__pm40` objects that need more than BLOCK0 for code, replace
the `[!pm40] region PMDATA` line in that copy with these three lines:

```text
[!pm40] region PMDATA BLOCK2 nw32 0xC4000 .. 0xC7FFF
[!pm40] region CODE2  BLOCK2 pm48 0xC0000 .. 0xC2AA9
[!pm40] overflow CODE CODE2
```

The low 16,384 normal words hold 10,922 complete instruction words. The
upper half stays available for PM coefficients. Check the link map for both
regions: they share a physical bank, so code fetches can contend with data.
Keep hot code in BLOCK0 by linking it first. No external RAM is required.

Compile the [audio kernels](../../docs/dsp-audio.md) once with the same
`-mcpu=adsp-21489` as the application. Start with `-Os` for effects and
`-O2` for the audio callback, gates, dynamics, EQ and strip processing.
Pass the hot C sources together with `--whole-program` and link the other
objects once. Keep any source already included by a unity build out of the
object list. For a production run use the board, serial port and runtime
sources in place of the test entry point, and check the ring independently
of the callback: each chain pointer addresses the **index** word of the
next descriptor, not the start of its four-word record.
