# Mixer firmware status

All results below come from simulators. We have not verified the images or timing on hardware.

## What works

- The compiler, assembler, linker and SPI boot tools target ADSP-21371 and ADSP-21489. The [simulator](https://github.com/OpenMixerProject/open-sharc-sim/tree/combined) distinguishes their memory maps, clocks and SDRAM controllers.
- The [C runtime](../crates/libsharc-rt/README.md) provides startup, allocation, memory, string and math functions. Independent [audio kernels](dsp-audio.md) cover selected ADI library operations, including filters, vector math and windows.
- The experimental [C++17 frontend](../tools/sharc-cxx/README.md) builds freestanding audio code through Clang, LLVM and the SHARC C backend.
- X32 DSP1 scene 4 took 57,728 cycles with either strict or fast math versus 59,259 with CCES at the same simulated clocks and SDRAM settings. Gate and compressor processing beat CCES on both targets.
- An adapted X32 DSP2 test image used 13,081 program words. All 40 output files matched the reference run without glitches. The rack peaked at 42,877 cycles per block and the band scene at 32,693.
- All four [WING bypass images](../tools/wing/README.md) booted in simulation, passed the audio transfer checks and stopped transmitting on overrun. Mixer and effects callbacks also run in separate test programs.
- The workspace suite passed, including separate host comparisons using glibc for decimal formatting, x86-64 for reference audio kernels and GCC for bit-field promotion rules.

## What is missing

- Production firmware validation, including WING processing beyond bypass, board boot and live audio checks.
- Full C and C++ library coverage and drop-in compatibility with ADI libraries. The simulator also lacks cycle-accurate SDRAM timing.
