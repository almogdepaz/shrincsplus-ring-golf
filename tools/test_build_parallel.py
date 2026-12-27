"""Exercise build.py with a small compiler fixture; no Lean installation required."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


@unittest.skipUnless(os.name == "posix", "uses a local executable for lean")
class ParallelBuildTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root / "src"
        self.src.mkdir()
        self.cache = self.root / ".build"
        self.summary = self.root / "summary.md"
        (self.root / "tools").mkdir()
        shutil.copyfile(Path(__file__).with_name("build.py"), self.root / "tools/build.py")
        for name in ("A", "B", "C"):
            (self.src / f"{name}.lean").touch()
        (self.src / "Root.lean").write_text("import A\nimport B\nimport C\n")
        lean = self.root / "lean"
        lean.write_text(f"#!{sys.executable} -B\n" + """
from pathlib import Path
import sys, time
if sys.argv[1:] == ["--version"]:
    print("Lean (version 4.33.1, test)")
    sys.exit(0)
src = Path(sys.argv[-1])
out = Path(sys.argv[sys.argv.index("-o") + 1])
if Path("overlap").exists() and src.stem != "Root":
    Path(src.stem + ".started").touch()
    deadline = time.monotonic() + 5
    while len(list(Path().glob("*.started"))) < 2:
        if time.monotonic() > deadline:
            sys.exit("no overlap")
        time.sleep(0.01)
for line in src.read_text().splitlines():
    if line.startswith("import ") and not (out.parent / (line[7:] + ".olean")).exists():
        sys.exit("missing dependency: " + line)
out.write_bytes(src.read_bytes())
if "broken" in src.read_text():
    sys.exit("broken input")
""")
        lean.chmod(0o755)

    def build(self, *args):
        return subprocess.run(
            [sys.executable, "-B", "tools/build.py", "Root", *args], cwd=self.root,
            env={**os.environ, "PATH": str(self.root), "LEAN_PATH": "",
                 "GITHUB_STEP_SUMMARY": str(self.summary)},
            text=True, capture_output=True, timeout=20)

    def test_timings_cover_only_this_build(self):
        self.summary.write_text("Earlier step output\n")
        for name in ("D", "E"):
            (self.src / f"{name}.lean").touch()
        result = self.build("--timings", "D", "E")
        self.assertEqual(result.returncode, 0, result.stderr)
        report = self.summary.read_text()
        self.assertTrue(report.startswith("Earlier step output\n"))
        self.assertIn("6 compiled, 0 cache hits", report)
        self.assertRegex(report, r"wall time: \d+\.\d\d s")
        if sys.platform == "linux":
            self.assertRegex(report, r"peak child RSS: [1-9]\d* KiB")
        rows = [json.loads(line) for line in (self.cache / "runs.jsonl").read_text().splitlines()]
        ranked = sorted(rows, key=lambda row: (-row["seconds"], row["module"]))
        self.assertEqual([line.strip() for line in report.splitlines() if line.startswith("    ")],
                         [f"{row['seconds']:.2f} s  {row['module']}" for row in ranked[:5]])

        self.summary.unlink()
        result = self.build("--parallel", "--timings")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("0 compiled, 4 cache hits", result.stdout)
        self.assertNotIn("Slowest", self.summary.read_text())
        self.summary.unlink()
        (self.src / "B.lean").write_text("changed")
        result = self.build("--parallel", "--timings")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("2 compiled, 2 cache hits", self.summary.read_text())

    def test_timings_require_a_successful_build(self):
        result = self.build("--timings", "--plan")
        self.assertEqual(result.returncode, 2)
        self.assertIn("--timings cannot be combined", result.stderr)
        self.assertFalse(self.summary.exists())
        (self.src / "C.lean").write_text("broken")
        result = self.build("--timings")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("broken input", result.stderr)
        self.assertFalse(self.summary.exists())

    def test_parallel_is_not_a_report_mode(self):
        for flag in ("--plan", "--check-imports", "--external-targets", "--source-size",
                     "--missing-tables", "--lake-globs"):
            with self.subTest(flag=flag):
                result = self.build("--parallel", flag)
                self.assertEqual(result.returncode, 2)
                self.assertIn("--parallel cannot be combined", result.stderr)
                self.assertFalse(self.cache.exists())

    def test_parallel_build_and_serial_cache_agree(self):
        (self.root / "overlap").touch()
        result = self.build("--parallel")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse(self.summary.exists())
        log = self.cache / "runs.jsonl"
        modules = [json.loads(line)["module"] for line in log.read_text().splitlines()]
        self.assertCountEqual(modules, ["A", "B", "C", "Root"])
        self.assertEqual(modules[-1], "Root")
        for flags in ((), ("--parallel",)):
            result = self.build(*flags)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertNotIn("Checking ", result.stdout)

    def test_failed_rebuild_does_not_publish_or_release_dependents(self):
        result = self.build()
        self.assertEqual(result.returncode, 0, result.stderr)
        (self.src / "A.lean").write_text("broken")
        result = self.build("--parallel")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("broken input", result.stderr)
        self.assertNotIn("Checking Root", result.stdout)
        self.assertFalse((self.cache / "A.sha256").exists())
        (self.src / "A.lean").write_text("fixed")
        result = self.build("--parallel")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual([s for s in result.stdout.splitlines() if s.startswith("Checking ")],
                         ["Checking A", "Checking Root"])
