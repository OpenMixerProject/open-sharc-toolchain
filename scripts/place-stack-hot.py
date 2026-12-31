#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-LD
"""Generate an X32 DSP2 memory description from a matched linker map and board profile.

    python3 scripts/place-stack-hot.py dsp2.mem profiled.map board.log --disassembly all.dis > candidate.mem

Supply gdbg `disas` output covering all code regions of the profiled image.
Replay PM fetch conflicts from T records, placing frequently accessed CODE2
functions first. A less active section can shift the next function to a better
cache set without padding. Without a listing only stack conflicts are optimized.
After linking candidate.mem, repeat the original command with --placed-map
candidate.map to tune promoted functions using their linked addresses.

Use the original map for the profiled PCs, even when relinking newer objects.
The section names, not the PCs, carry over to that link. Remeasure the image:
displacing cold code and changing instruction-cache sets can affect other scenes.
"""

import argparse
import re
from collections import Counter
from pathlib import Path


# TRLC-LINKS: REQ-TC-1643
def functions(path):
    for line in path.read_text().splitlines():
        fields = line.split()
        if len(fields) < 8 or fields[1] != "pm48" or fields[-2] != "region":
            continue
        region = fields[-1]
        name = fields[0].removesuffix("." + region)
        if re.fullmatch(r"\.text\.[\w.$-]+", name):
            yield name, range(int(fields[2], 16), int(fields[4], 16) + 1), region, name != fields[0]


# TRLC-LINKS: REQ-TC-1643
def cache_misses(windows, shifts):
    counts = []
    for window in windows:
        recent = [-1] * 16
        older = [-1] * 16
        total = 0
        for name, tag in window:
            index = (tag + shifts.get(name, 0)) & 15
            if recent[index] != tag:
                total += older[index] != tag
                older[index], recent[index] = recent[index], tag
        counts.append(total)
    return counts


# TRLC-LINKS: REQ-TC-1643
def cache_windows(sections, traces):
    # ADSP-21371: each PM transfer competes with the fetch at PC+2. The low
    # four bits select one of 16 two-way LRU sets. Keep original addresses as
    # unique tags and shift only the set index for each candidate placement.
    owner = {pc: name for name, span in sections.items() for pc in span}
    return [[(owner.get(pc), pc + 2) for pc in trace] for trace in traces]


# TRLC-LINKS: REQ-TC-1643
def cache_order(sections, traces, start):
    windows = cache_windows(sections, traces)
    hits = Counter(name for window in windows for name, _ in window if name)
    shifts = {}
    order = []

    for name, _ in hits.most_common():
        # One representative per residue. Break ties by size, then map order.
        candidates = {0: None}
        for cold, span in sections.items():
            if cold not in hits and cold not in order:
                candidates.setdefault(len(span), cold)
        scores = {}
        for size in sorted(candidates):
            if size % 16 not in scores:
                shifts[name] = start + size - sections[name].start
                scores[size % 16] = (sum(cache_misses(windows, shifts)), size)
        _, size = min(scores.values())
        if size:
            order.append(candidates[size])
            start += size
        shifts[name] = start - sections[name].start
        order.append(name)
        start += len(sections[name])
    return order


# TRLC-LINKS: REQ-TC-1643
def refine(order, promoted, original, placed, traces, executed):
    windows = cache_windows(original, traces)
    shifts = {name: span.start - original[name].start for name, span, _, _ in placed if name in original}
    code = {name: span for name, span, region, _ in placed if region == "CODE2"}
    cold = [name for name, span, region, overflow in placed if region == "CODE2" and overflow
            and name in original and executed.isdisjoint(original[name]) and name not in order]
    active = {name for window in windows for name, _ in window if name}
    before = cache_misses(windows, shifts)
    for hot in promoted:
        if hot not in active:
            continue
        best = sum(before)
        choice = None
        seen = set()
        for name in sorted(cold, key=lambda n: len(code[n])):
            size = len(code[name])
            if code[name].start <= code[hot].start or size % 16 == 0:
                continue
            # Moving a section forward also shifts every intervening fetch.
            moved = frozenset(n for n in active & code.keys() if code[hot].start <= code[n].start < code[name].start)
            key = size % 16, moved
            if key in seen:
                continue
            seen.add(key)
            trial = shifts | {n: shifts[n] + size for n in moved}
            after = cache_misses(windows, trial)
            if sum(after) < best and all(a <= b for a, b in zip(after, before, strict=True)):
                best = sum(after)
                choice = name, trial, after
        if choice:
            name, shifts, before = choice
            order.insert(order.index(hot), name)
            cold.remove(name)


# TRLC-LINKS: REQ-TC-1643
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("memory", type=Path)
    parser.add_argument("link_map", type=Path)
    parser.add_argument("profile", type=Path)
    parser.add_argument("--disassembly", type=Path)
    parser.add_argument("--placed-map", type=Path)
    args = parser.parse_args()
    if args.placed_map and not args.disassembly:
        parser.error("--placed-map requires --disassembly")
    memory = args.memory.read_text().splitlines()
    rules = [line.partition("#")[0].split() for line in memory]
    regions = {r[1]: r[2] for r in rules if r[:1] == ["region"]}
    catchall = ["place", ".text", ".text.*", "CODE"]
    if (
        not regions.get("STACK")
        or regions.get("CODE3") != regions["STACK"]
        or not regions.get("CODE2")
        or regions["CODE2"] == regions["STACK"]
        or rules.count(catchall) != 1
    ):
        parser.error("expected the X32 DSP2 map with CODE3 in the stack block and CODE2 outside it")

    # Only overflowing .text sections get the .CODE3 suffix. Use the region
    # summary's input ranges, not the symbol table (which also lists aliases).
    inputs = list(functions(args.link_map))
    sections = {n: span for n, span, region, _ in inputs if region == "CODE3"}
    code2 = {n: span for n, span, region, overflow in inputs if region == "CODE2" and overflow}
    if not sections:
        parser.error("no CODE3 function sections in linker map")

    pm = set()
    executed = set()
    traces = []
    if args.disassembly:
        for line in args.disassembly.read_text().splitlines():
            match = re.match(r"(?:\(sharc\))?\s*0x([\da-fA-F]+)\s+.*\bPM\(", line)
            if match:
                pm.add(int(match[1], 16))
        if not pm:
            parser.error("expected a gdbg listing with PM accesses")

    # Take a peak, not a sum: repeating a scene must not raise its priority.
    peak = Counter()
    block = None
    complete = False
    with args.profile.open() as log:
        for line in log:
            if line.startswith("START "):
                block = Counter()
                traces.append([])
            elif pm and block is not None and line.startswith("T "):
                pc = int(line.split()[1], 16)
                executed.add(pc)
                if pc in pm:
                    traces[-1].append(pc)
            elif block is not None and line.startswith("FB "):
                _, pc, cycles = line.split()
                address = int(pc, 16)
                for name, span in sections.items():
                    if address in span:
                        block[name] += int(cycles)
                        break
            elif block is not None and line.strip() == "STOP":
                peak |= block
                complete = True
                block = None
    if not complete or block is not None:
        parser.error("expected complete START/STOP windows in board profile")
    if args.disassembly and not any(traces):
        parser.error("no profiled T records match the PM listing")

    # Once PM-heavy functions have first claim on CODE2, promoting a stack
    # user mainly displaces cold code. Accept one stall per two words then.
    # Preserve the conservative one-for-one threshold for stack-only profiles.
    words_per_stall = 2 if args.disassembly else 1
    promoted = [name for name, span in sections.items() if peak[name] * words_per_stall >= len(span)]
    order = []
    if args.disassembly:
        start = next(int(r[4], 0) for r in rules if r[:2] == ["region", "CODE2"])
        order = cache_order(code2, traces, start)
    order.extend(promoted)
    if args.placed_map:
        placed = list(functions(args.placed_map))
        original = {n: span for n, span, _, _ in inputs}
        if ([n for n, _, region, overflow in placed if region == "CODE2" and not overflow and n in order] != order
                or {n: len(span) for n, span, _, _ in placed} != {n: len(span) for n, span in original.items()}):
            parser.error("expected the first placement map for the same functions and sizes")
        refine(order, promoted, original, placed, traces, executed)
    for i, line in enumerate(memory):
        if rules[i] == catchall:
            for name in order:
                print(f"place {name} CODE2")
        print(line)


if __name__ == "__main__":
    main()
