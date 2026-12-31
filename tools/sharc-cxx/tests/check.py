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
cpu = '-mcpu=adsp-2137x'
cc = root / 'target/release/sharc-cc'
dbg = root.parent / 'open-sharc-sim/target/release/sharc-dbg'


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
    ids = range(1, 10)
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
        result = run(f'fx{effect}', [*link, payload, heap], len(expected_values)+1,
                     symbol='samples', compiler=[cc, cpu])
        if len(result) != len(expected_values)+1 or result[1] != expected_values[0]:
            raise SystemExit(f'FX {effect}: missing samples or wrong transfer ID: {result}')
        error = max(abs(x-y) for x, y in zip(result[2:], expected_values[1:], strict=True))
        print(f'FX {effect}: block {blocks}, max PCM32 error {error}')
        # Allow two 24-bit steps. Host and target use different libm.
        if error > 512:
            raise SystemExit(f'FX {effect}: sample mismatch: {result}')


with TemporaryDirectory() as directory:
    tmp = Path(directory)
    dsp = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else tmp
    effects = dsp / 'src/effects'
    wing = dsp / 'targets/wing'
    # Included by the board headers, unused in these images.
    for header in ['assert', 'complex', 'filter', 'matrix', 'stats', 'window']:
        (tmp / f'{header}.h').touch()
    # Put the board definitions ahead of the shared effects headers.
    driver = [tool / 'sharc-cxx', cpu]
    modes = tmp / 'modes.cpp'
    modes.write_text('''
        struct FX { int process(); };
        #pragma optimize_for_space
        extern "C" int reset();
        extern "C" int init() { return 1; }
        extern "C" int setup() { return 2; }
        #pragma optimize_as_cmd_line
        extern "C" int reset() { return 3; }
        #pragma optimize_for_speed
        int FX::process() { return 4; }
    ''')
    other = tmp / 'other.cpp'
    other.write_text('extern "C" int other() { return 5; }')
    generated = subprocess.check_output([*driver, '-Os', '--emit-c', modes, other], text=True)
    mode = 'as_cmd_line'
    seen = {}
    for line in generated.splitlines():
        if line.startswith('#pragma optimize_'):
            mode = line.removeprefix('#pragma optimize_')
        if match := re.search(r'(init|setup|reset|processEv|other)\(.*\)\{$', line):
            seen[match[1]] = mode
    if seen != dict(init='for_space', setup='for_space', reset='as_cmd_line',
                    processEv='for_speed', other='as_cmd_line'):
        raise SystemExit(f'wrong optimization modes: {seen}')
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
    for expr, message in [('(Empty*)a-(Empty*)b', 'pointer difference'), ('sizeof("abcd")', 'sub-word string'),
                          ('sizeof(Empty)', 'sub-word layout'), ('sizeof a++', 'parenthesize')]:
        bad = tmp / 'unsupported.cpp'
        bad.write_text('struct Empty {}; float g[2];\n'
                       f'int distance(float *a, float *b) {{return {expr};}}')
        result = subprocess.run([*cxx, '-c', bad, '-o', tmp / 'bad.o'], check=False,
                                text=True, capture_output=True)
        if not result.returncode or message not in result.stderr:
            raise SystemExit(f'missing diagnostic for {expr}: {result.stderr}')
    irq = tmp / 'irq.cpp'
    irq.write_text('''extern "C" {
#pragma section("seg_int_code")
#pragma interrupt_complete
void handler() { asm("nop;"); __builtin_nop(); }
}''')
    assembly = tmp / 'irq.s'
    subprocess.run([*cxx, '-Os', '-S', irq, '-o', assembly], check=True)
    text = assembly.read_text()
    if 'seg_int_code' not in text or 'RTI' not in text or 'llvm.metadata' in text or text.count('NOP') < 2:
        raise SystemExit(f'incorrect interrupt lowering: {text}')
    run('words', ['-O2', tests / 'words.cpp', tests / 'words.c'])
    layout = (tmp / 'words.map').read_text()
    for section, name in [('.data3', '_buffer'), ('.text.read_word', '_read_word')]:
        if not re.search(rf' g {re.escape(section)} +{name}\b', layout):
            raise SystemExit(f'{name} was not placed in {section}')
    run('streams', ['-O2', tests / 'streams.cpp'])
    run('streams_size', ['-Os', tests / 'streams.cpp'])
    run('planes', ['-O2', tests / 'planes.cpp'])
    run('planes_size', ['-Os', tests / 'planes.cpp'])
    run('spectrum', ['-O2', tests / 'spectrum.cpp'])
    run('spectrum_size', ['-Os', tests / 'spectrum.cpp'])
    run('scatter', ['-O2', tests / 'scatter.cpp'])
    run('scatter_size', ['-Os', tests / 'scatter.cpp'])
    run('lifetime', [tests / 'caller.c', tests / 'lifetime.cpp', tests / 'arena.c'])
    if len(sys.argv) == 1:
        sys.exit(0)
    run('spi', ['-Os', dsp / 'tests/host/test_dsp2_spi_rx.cpp', '-lm'], status=0)
    subprocess.run([*cxx, '-Os', '-DX32_DSP2_OVERLAYS', f'-I{dsp}/src/overlay', '-c',
                    dsp / 'targets/x32/dsp2/src/fx_overlay.cpp', '-o', tmp / 'overlay.o'], check=True)
    common = [effects / 'fxBase.cpp', tests / 'arena.c']
    bench = ['-O2', *common, tests / 'ticks.c']
    gain = run('rack', [*bench, tests / 'rack.cpp'], 36)
    # Exact arithmetic expectations for the gain and channel swap.
    left = [-1536 * (i + 1) for i in range(16)]
    right = [-3072 * (i + 2) for i in range(16)]
    if gain[1:] != [17, 116, *left, *right, 1]:
        raise SystemExit(gain)
    print(f'cycles: gain {gain[0]}')
    audio = ['-Os', '-fwhole-program', *common, effects / 'fxFactory.cpp',
             tests / 'audio.cpp', effects / 'fxOverdrive.cpp', '-lm']
    run('x32', [*audio, effects / 'audio.cpp', effects / 'rta.cpp', effects / 'fastApproxMath.cpp'])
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
