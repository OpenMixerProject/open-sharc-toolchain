#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Build unchanged OpenAudioDSP sources and execute on the sibling simulator."""
import re
import runpy
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

tests = Path(__file__).resolve().parent
tool = tests.parent
root = tool.parents[1]
dsp = Path(sys.argv[1]).resolve()
effects = dsp / 'src/effects'
wing = dsp / 'targets/wing'
cpu = '-mcpu=adsp-2137x'
cc = root / 'target/release/sharc-cc'
dbg = root.parent / 'open-sharc-sim/target/release/sharc-dbg'

# Native C/C++ (-O2 -ffp-contract=off), second block, left then right.
# Regenerate both PCM32 arrays with native-reference.py ../../OpenAudioDSP
# from the toolchain root. Numerical tolerances and cycle budgets below are
# independent project regression thresholds, not native timing measurements.
reference = [
    -108065416, -15748652, -65508948, -90770760, -72388144, -30195490, 14914381, 50697972,
    72997928, 82664456, 82834184, 77179264, 68937384, 60528244, 53518360, 48751004,
    15106112, -8539446, 3531196, 9866908, 5539720, -4597684, -15403692, -23838414,
    -28856262, -30668470, -30070526, -27998038, -25276326, -22521864, -20133526, -18326302,
]


def run(name, args, count=0, *, symbol=None, status=73, compiler=None):
    image, symbols = tmp / f'{name}.elf', tmp / f'{name}.map'
    subprocess.run([*(compiler or cxx), *args, '-Map', symbols, '-o', image], check=True)
    commands = 'c 6000000000\n' if symbol == 'samples' else 'c 200000000\n'
    if (count and not symbol) or '-DFULL_RACK' in args:
        layout = symbols.read_text()
        if not count and ('8fxCreate' not in layout or 'fxChorus7processEv' not in layout):
            raise SystemExit('missing runtime factory or unselected effect')
        for line in layout.splitlines():
            if re.match(r'\w+ +\w+ +(?:pm48|nw32) .*used +[1-9]', line) or (' = g __ZN8fxKernel' in line and '7processEv' in line):
                print(line)
    if count:
        symbol = symbol or name + '_result'
        addr = re.search(rf'(0x\w+) g \.bss +_{symbol}\b', symbols.read_text())[1]
        commands += f'x {addr} {count}\n'
    log = subprocess.check_output([dbg, cpu, image], input=commands + 'regs\nq\n', text=True)
    if 'Idle at' not in log or not re.search(rf'\bR0 +0x\w+ +fix {status}\b', log):
        raise SystemExit(f'{name} failed:\n{log}')
    print(name, 'passed')
    return list(map(int, re.findall(r'\(fix (-?\d+),', log)))


def sweep(sources, objects, heap, mem):
    # Compile once. Each input is a separately linked C object, so the factory
    # and virtual calls cannot specialize to the selected controller ID.
    obj = tmp / 'factory.o'
    subprocess.run([*cxx, '-Os', '-c', tests / 'sweep.cpp', *sources, '-o', obj], check=True)
    link = ['-Os', '-T', mem, tests / 'sdram.s', obj, *objects, tests / 'ticks.c', '-lm']
    vectors = (tests / 'rack-vectors.txt').read_text().splitlines()
    ids = [i for i in range(1, 43) if i != 25]
    if len(vectors) != 3 * len(ids):
        raise SystemExit('incomplete effect vectors')
    for i, expected in enumerate(ids):
        header, data, reference = vectors[3*i:3*i+3]
        effect, blocks = map(int, header.split())
        words = data.split()
        expected_values = list(map(int, reference.split()))
        if effect != expected or len(expected_values) != (97 if effect == 9 else 33):
            raise SystemExit(f'invalid vector for {expected}')
        payload = tmp / 'packet.c'
        values = ','.join('0x' + word for word in words) or '0'
        payload.write_text(f'volatile unsigned selection={effect}; unsigned blocks={blocks}, '
                           f'length={len(words)}, frames[]={{ {values} }};')
        allocator = [heap]
        if effect == 17:
            # SDD-3000's clock stamps alone occupy 4096 words. Verify the
            # real heap refuses it before testing the DSP in a larger arena.
            run('sdd-no-space', [*link, payload, heap], compiler=[cc, cpu], status=4)
            allocator = ['-DARENA_WORDS=4608', tests / 'arena.c']
        result = run(f'fx{effect}', [*link, payload, *allocator], len(expected_values)+1,
                     symbol='samples', compiler=[cc, cpu])
        if len(result) != len(expected_values)+1 or result[1] != expected_values[0]:
            raise SystemExit(f'FX {effect}: missing samples or wrong transfer ID: {result}')
        error = max(abs(x-y) for x, y in zip(result[2:], expected_values[1:], strict=True))
        print(f'FX {effect}: block {blocks}, max PCM32 error {error}')
        # Allow 2 ppm of full scale for the modulated Dimension D and Leslie
        # delays, two 24-bit steps elsewhere. Host and target use different libm.
        if error > (4295 if effect in (18, 32) else 512):
            raise SystemExit(f'FX {effect}: sample mismatch: {result}')


with TemporaryDirectory() as directory:
    tmp = Path(directory)
    # Included by the board headers, unused in these images.
    for header in ['assert', 'complex', 'filter', 'matrix', 'stats', 'stdio', 'window']:
        (tmp / f'{header}.h').touch()
    # Put the board definitions ahead of the shared effects headers.
    driver = [tool / 'sharc-cxx', cpu]
    includes = [f'-I{effects}', f'-I{dsp}/include', f'-I{tmp}']
    wing_includes = [f'-I{wing}', *includes, f'-I{dsp}/src/mixer/strip']
    cxx = [*driver, f'-I{dsp}/targets/x32/dsp2/src', *includes]
    if len(sys.argv) == 4:
        # Use the board's source list rather than a reduced test factory.
        allocator, dbg = map(Path, sys.argv[2:])
        board = runpy.run_path(str(wing / 'build.py'))
        sources = board['FX']
        # Leave the eight WING delay slots (0x200000..0x57ffff) alone.
        # PM address 0x3c0000 maps to normal address 0x5a0000.
        mem = tmp / 'rack.mem'
        script = (root / 'crates/sharc-ld/mem/adsp21371.mem').read_text()
        script = script.replace('overflow CODE CODE2', 'overflow CODE EXTCODE')
        script = script.replace('overflow DATA DATA3', 'overflow DATA EXT2')
        script = script.replace('pm48 0x200000 .. 0x2FFFFF', 'pm48 0x3C0000 .. 0x3FFFFF')
        script = script.replace('nw32 0x480000 .. 0x3FFFFFF', 'nw32 0x580000 .. 0x59FFFF')
        mem.write_text(script)
        rack = []
        for source in [allocator, *(dsp / f for f in sources)]:
            if source.suffix == '.cpp':
                rack.append(source)
                continue
            obj = tmp / (source.name + '.o')
            subprocess.run([root / 'target/release/sharc-cc', cpu, '-Os', '-D__ADSP21000__',
                            f'-I{dsp}/include', f'-I{tool}/include', '-c', source, '-o', obj], check=True)
            rack.append(obj)
        audio = ['-Os', '-DFULL_RACK', '-T', mem, tests / 'sdram.s', tests / 'audio.cpp', '-lm', *rack]
        run('x32', [*audio, effects / 'audio.cpp', effects / 'rta.cpp'])
        sweep([dsp / s for s in sources if s.endswith('.cpp')],
              [tmp / (Path(s).name + '.o') for s in sources if s.endswith('.c')],
              tmp / (allocator.name + '.o'), mem)
        cxx = [*driver, *wing_includes]
        run('wing', ['-DWING_DSP=4', *audio, wing / 'audio.cpp'])
        # Use OpenAudioDSP's host routing test double, limited to static gains.
        host = (dsp / 'tests/host/run.sh').read_text()
        fixture = host.split('cat > "$build/filter.h" <<\'EOF\'\n', 1)[1].split('\nEOF', 1)[0]
        (tmp / 'filter.h').write_text(fixture)
        (tmp / 'assert.h').write_text('#define assert(x) do { if (!(x)) for (;;) {} } while (0)\n')
        for n, checks in enumerate((1872, 1088, 592, 520), 1):
            args = ['-Os', '-T', mem, tests / 'sdram.s', f'-DWING_DSP={n}',
                    wing / 'audio.cpp', wing / 'audio_test.cpp', '-lm']
            if n == 4:
                args.extend(rack)
            for s in board['MIXER'] if n != 4 else ():
                obj = tmp / (Path(s).name + '.o')
                subprocess.run([cc, cpu, '-Os', '-D__ADSP21000__', '-Dpm=__pm', f'-DWING_DSP={n}',
                                *wing_includes, f'-I{tool}/include', '-c', dsp / s, '-o', obj], check=True)
                args.append(obj)
            report = run(f'mixer{n}', args, 4, symbol='wing_test_result', status=0)
            if report != [checks, 0, n, 48000]:
                raise SystemExit(report)
            print('WING checks:', report)
        sys.exit(0)
    kernel = tmp / 'phase90.o'
    subprocess.run([root / 'target/release/sharc-cc', cpu, '-O2', '-D__ADSP21000__',
                    f'-I{dsp}/include', f'-I{tool}/include', '-c',
                    dsp / 'src/modulation/phase90.c', '-o', kernel], check=True)
    for expr, message in [('a-b', 'pointer difference'), ('sizeof("abcd")', 'sub-word string'),
                          ('sizeof(Empty)', 'sub-word layout'), ('sizeof a++', 'parenthesize'),
                          ('(unsigned)&g[1] - (unsigned)g', 'constant pointer'),
                          ('(unsigned)((float*)0x80000 + 1) - 0x80000', 'constant pointer')]:
        bad = tmp / 'unsupported.cpp'
        bad.write_text('struct Empty {}; float g[2];\n'
                       f'int distance(float *a, float *b) {{return {expr};}}')
        result = subprocess.run([*cxx, '-c', bad, '-o', tmp / 'bad.o'], check=False,
                                text=True, capture_output=True)
        if not result.returncode or message not in result.stderr:
            raise SystemExit(f'missing diagnostic for {expr}: {result.stderr}')
    run('words', ['-O2', tests / 'words.cpp', tests / 'words.c'])
    layout = (tmp / 'words.map').read_text()
    for section, name in [('.data3', '_buffer'), ('.text.read_word', '_read_word')]:
        if not re.search(rf' g {re.escape(section)} +{name}\b', layout):
            raise SystemExit(f'{name} was not placed in {section}')
    run('streams', ['-O2', tests / 'streams.cpp'])
    run('spi', ['-Os', dsp / 'tests/host/test_dsp2_spi_rx.cpp', '-lm'], status=0)
    subprocess.run([*cxx, '-Os', '-DX32_DSP2_OVERLAYS', f'-I{dsp}/src/overlay', '-c',
                    dsp / 'targets/x32/dsp2/src/fx_overlay.cpp', '-o', tmp / 'overlay.o'], check=True)
    run('lifetime', [tests / 'caller.c', tests / 'lifetime.cpp', tests / 'arena.c'])
    common = [effects / 'fxBase.cpp', tests / 'arena.c']
    bench = ['-O2', *common, tests / 'ticks.c']
    gain = run('rack', [*bench, tests / 'rack.cpp'], 36)
    # Exact arithmetic expectations for the gain and channel swap.
    left = [-1536 * (i + 1) for i in range(16)]
    right = [-3072 * (i + 2) for i in range(16)]
    if gain[1:] != [17, 116, *left, *right, 1]:
        raise SystemExit(gain)
    phase = run('phase', [*bench, tests / 'phase.cpp', kernel], 36)
    if len(phase) != 36 or phase[1:3] != [9, 103] or phase[-1] != 1:
        raise SystemExit(phase)
    errors = [abs(a-b) for a, b in zip(phase[3:-1], reference, strict=True)]
    print(f'cycles: gain {gain[0]}, phase {phase[0]}; PCM32 error: max {max(errors)}, '
          f'mean {sum(errors)/len(errors):.2f}')
    if max(errors) > 256:
        raise SystemExit('Phase 90 differs by more than one 24-bit PCM step')
    audio = ['-Os', '-fwhole-program', *common, effects / 'fxFactory.cpp',
             tests / 'audio.cpp', kernel, '-lm']
    run('x32', [*audio, effects / 'audio.cpp', effects / 'rta.cpp'])
    for source in sorted(effects.glob('*.cpp')):
        subprocess.run([*cxx, '-Os', '-c', source, '-o', tmp / 'effect.o'], check=True)
    cxx = [*driver, *wing_includes]
    callback = run('callback', ['-O2', '-fno-unroll-loops', '-DWING_DSP=4', *common,
                                tests / 'ticks.c', tests / 'callback.cpp', wing / 'audio.cpp',
                                effects / 'fxOverdrive.cpp', '-lm'], 35)
    # Native second wet block, left then right (native-reference.py).
    wet = [-13921286, -12009887, -10071866, -8106600, -6113450, -4091754, -2040829, 40025,
           2118799, 4163512, 6174932, 8153801, 10100841, 12016752, 13902214, 15757888,
           -1927341, -2952782, -3969294, -4976978, -5975931, -6966252, -7948034, -8921372,
           -9886360, -10843087, -11791642, -12732117, -13664597, -14589169, -15505918, -16414928]
    if len(callback) != 35 or callback[-1] != 1:
        raise SystemExit(callback)
    error = max(abs(a-b) for a, b in zip(callback[2:-1], wet, strict=True))
    print(f'WING bypass {callback[0]}, Overdrive {callback[1]}, max PCM32 error {error}')
    if error > 32:
        raise SystemExit(callback)
    # Round the measured simulator intervals up to the next 100 cycles.
    if not (0 < callback[0] <= 1100 and 0 < callback[1] <= 12100):
        raise SystemExit('WING callback exceeded the project cycle budget')
    run('wing', ['-DWING_DSP=4', *audio, wing / 'audio.cpp'])
    for n in range(1, 4):
        subprocess.run([*cxx, f'-DWING_DSP={n}', '-c', wing / 'audio.cpp',
                        '-o', tmp / 'strip.o'], check=True)
