#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Print PCM32 references using native C/C++, not the SHARC compiler or simulator.

From the toolchain root:
    python3 tools/sharc-cxx/tests/native-reference.py ../../OpenAudioDSP

CC and CXX may select other native compilers. Unused platform headers and the
cycle counter are stubbed; fclipf is a scalar clamp. The test inputs, adapters,
routing and DSP kernels are compiled unchanged. Host object sizes and cycle
counts are not references.
"""

import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def main():
    tests = Path(__file__).resolve().parent
    dsp = Path(sys.argv[1]).resolve()
    effects = dsp / 'src/effects'
    with TemporaryDirectory(prefix='sharc-native-', dir='/tmp') as directory:
        tmp = Path(directory)
        for header in ['matrix', 'vector', 'stats', 'window', 'filter']:
            (tmp / f'{header}.h').touch()
        (tmp / 'builtins.h').write_text(
            'static inline float fclipf(float x, float limit) {\n'
            '    return x > limit ? limit : x < -limit ? -limit : x;\n'
            '}\n')
        flags = ['-O2', '-ffp-contract=off', '-Dpm=', '-Wno-unknown-pragmas',
                 '-Wno-macro-redefined', f'-I{effects}', f'-I{dsp}/include', f'-I{tmp}']
        kernel = tmp / 'phase90.o'
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c99', '-O2', '-ffp-contract=off',
                        f'-I{dsp}/include', '-c', dsp / 'src/modulation/phase90.c',
                        '-o', kernel], check=True)
        for name, board, start, end, sources, defines in [
            ('phase', dsp / 'targets/x32/dsp2/src', 3, 35, [kernel], []),
            ('callback', dsp / 'targets/wing', 2, 34,
             [dsp / 'targets/wing/audio.cpp', effects / 'fxOverdrive.cpp'], ['-DWING_DSP=4']),
        ]:
            wrapper = tmp / f'{name}.cpp'
            wrapper.write_text(
                '#define main reference_main\n'
                f'#include "{tests / (name + ".cpp")}"\n'
                '#undef main\n'
                'extern "C" unsigned ticks() { return 0; }\n'
                'int main() {\n'
                f'    if (reference_main() != 73 || {name}_result[{end}] != 1) return 1;\n'
                f'    for (int i = {start}; i < {end}; ++i)\n'
                f'        printf("%d%s", {name}_result[i], i == {end - 1} ? "\\n" : ", ");\n'
                '}\n')
            image = tmp / name
            subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++11', f'-I{board}',
                            *flags, *defines, wrapper, effects / 'fxBase.cpp',
                            *sources, '-lm', '-o', image], check=True)
            print(f'{name}: {subprocess.check_output([image], text=True).strip()}')


if __name__ == '__main__':
    main()
