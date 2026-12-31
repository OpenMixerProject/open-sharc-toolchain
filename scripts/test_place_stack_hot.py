# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-LD
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class Placement(unittest.TestCase):
    # TRLC-LINKS: REQ-TC-1643
    def test_stable_order_breaks_three_way_conflict(self):
        script = Path(__file__).with_name("place-stack-hot.py")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "mem").write_text(
                "region CODE2 B2 pm48 0xc0000 .. 0xc00ff\nregion CODE3 B3 pm48 0xe0000 .. 0xe00ff\n"
                "region STACK B3 nw32 0xe1000 .. 0xe1fff\nplace .text .text.* CODE\n"
            )
            (root / "map").write_text(
                ".text.hot.CODE2 pm48 0xc0000 .. 0xc000f 16 words region CODE2\n"
                ".text.first.CODE2 pm48 0xc0010 .. 0xc0011 2 words region CODE2\n"
                ".text.second.CODE2 pm48 0xc0012 .. 0xc0013 2 words region CODE2\n"
                ".text.stack.CODE3 pm48 0xe0000 .. 0xe0003 4 words region CODE3\n"
                ".text.cold.CODE3 pm48 0xe0004 .. 0xe0008 5 words region CODE3\n"
            )
            # All three PM transfers select set 2. Either cold function can
            # shift hot into set 4; the first in linker order must win.
            pcs = ["90000", "90010", "c0000"]
            (root / "dis").write_text("".join(f"  0x{pc}  R0 = PM(0, I8)\n" for pc in pcs))
            (root / "log").write_text(
                "START 0\n" + "".join(f"T {pc} 1\n" for pc in pcs * 3) + "FB e0000 2\nFB e0004 2\nSTOP\n"
            )
            for seed in (1, 42):
                result = subprocess.check_output(
                    [sys.executable, script.resolve(), "mem", "map", "log", "--disassembly", "dis"],
                    cwd=root, env={**os.environ, "PYTHONHASHSEED": str(seed)}, text=True,
                )
                self.assertEqual(result.splitlines()[-4:], [
                    "place .text.first CODE2", "place .text.hot CODE2",
                    "place .text.stack CODE2", "place .text .text.* CODE",
                ])

    # TRLC-LINKS: REQ-TC-1643
    def test_promoted_function_conflicts_only_after_linking(self):
        script = Path(__file__).with_name("place-stack-hot.py").resolve()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "mem").write_text(
                "region CODE2 B2 pm48 0xc0000 .. 0xc00ff\nregion CODE3 B3 pm48 0xe0000 .. 0xe00ff\n"
                "region STACK B3 nw32 0xe1000 .. 0xe1fff\nplace .text .text.* CODE\n"
            )
            (root / "map").write_text(
                ".text.cold.CODE2 pm48 0xc0000 .. 0xc0001 2 words region CODE2\n"
                ".text.stack.CODE3 pm48 0xe0005 .. 0xe0008 4 words region CODE3\n"
            )
            (root / "placed").write_text(
                ".text.stack pm48 0xc0000 .. 0xc0003 4 words region CODE2\n"
                ".text.cold.CODE2 pm48 0xc0004 .. 0xc0005 2 words region CODE2\n"
            )
            pcs = ["90000", "90010", "e0005", "90002", "90012"]
            (root / "dis").write_text("".join(f"  0x{pc}  R0 = PM(0, I8)\n" for pc in pcs))
            (root / "log").write_text(
                "START 0\n" + "".join(f"T {pc} 1\n" for pc in pcs[:3] * 4) + "FB e0005 2\nSTOP\n"
            )
            cmd = [sys.executable, script, "mem", "map", "log", "--disassembly", "dis", "--placed-map", "placed"]
            for seed in (1, 42):
                result = subprocess.check_output(cmd, cwd=root, text=True, env={**os.environ, "PYTHONHASHSEED": str(seed)})
                self.assertEqual(result.splitlines()[-3:], [
                    "place .text.cold CODE2", "place .text.stack CODE2", "place .text .text.* CODE",
                ])
            # A smaller loss in another window must veto the move.
            with (root / "log").open("a") as log:
                log.write("START 1\n" + "".join(f"T {pc} 1\n" for pc in pcs[2:] * 2) + "STOP\n")
            self.assertNotIn("place .text.cold", subprocess.check_output(cmd, cwd=root, text=True))
