#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Print PCM32 references using native C/C++, not the SHARC compiler or simulator.

From the toolchain root:
    python3 tools/sharc-cxx/tests/native-reference.py ../../OpenAudioDSP

CXX may select another native compiler. Unused platform headers and the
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
        wing = dsp / 'targets/wing'
        wrapper = tmp / 'callback.cpp'
        wrapper.write_text(
            '#define main reference_main\n'
            f'#include "{tests / "callback.cpp"}"\n'
            '#undef main\n'
            'extern "C" unsigned ticks() { return 0; }\n'
            'int main() {\n'
            '    if (reference_main() != 73 || callback_result[34] != 1) return 1;\n'
            '    for (int i = 2; i < 34; ++i)\n'
            '        printf("%d%s", callback_result[i], i == 33 ? "\\n" : ", ");\n'
            '}\n')
        image = tmp / 'callback'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++11', f'-I{wing}',
                        *flags, '-DWING_DSP=4', wrapper, effects / 'fxBase.cpp',
                        wing / 'audio.cpp', effects / 'fxOverdrive.cpp', '-lm', '-o', image], check=True)
        print('callback:', subprocess.check_output([image], text=True).strip())


if __name__ == '__main__':
    main()
