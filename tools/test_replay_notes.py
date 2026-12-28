"""Exercise the public replay command in a miniature checkout."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


TOOL = Path(__file__).with_name("replay_notes.py").resolve()


class ReplayTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.notes = self.root / "docs/reduction"
        self.scripts = self.notes / "scripts"
        self.scripts.mkdir(parents=True)
        self.manifest = self.notes / "replay.toml"
        self.summary = self.root / "summary"

    def add(self, name, code, fields='lines = ["total 12"]'):
        (self.scripts / f"{name}.py").write_text(code)
        with (self.notes / "Note.md").open("a") as note:
            print(f"See scripts/{name}.py: total 12", file=note)
        with self.manifest.open("a") as out:
            print(f'[{name}]\nnote = "Note.md"\n{fields}', file=out)

    def replay(self, *args, path=None):
        env = dict(os.environ, GITHUB_STEP_SUMMARY=str(self.summary))
        if path is not None:
            env["PATH"] = path
        return subprocess.run([sys.executable, "-I", "-B", TOOL, *args], cwd=self.root,
                              env=env, capture_output=True, text=True, timeout=15)

    def test_isolated_replay_and_summary(self):
        self.add("sample", """
import sys
from pathlib import Path
assert sys.flags.isolated and sys.dont_write_bytecode and __debug__
assert Path("docs/reduction/Note.md").is_file()
Path(sys.argv[1], "data").write_text("test")
print("total 12")
print("second check")
""", 'args = ["{out}"]\nlines = ["total 12", "second check"]')
        run = self.replay()
        self.assertEqual(run.returncode, 0, run.stderr)
        summary = self.summary.read_text()
        self.assertIn("sample.py", summary)
        self.assertIn("Note.md", summary)
        self.assertRegex(summary, r"pass \| 0 \| [0-9.]+ \| [1-9][0-9]*")

    def test_requires_full_stdout_lines_and_success(self):
        self.add("different", 'import sys; print("total 120"); print("total 12", file=sys.stderr)')
        self.add("failed", 'print("total 12"); raise SystemExit(7)')
        self.add("later", 'print("total 12")')
        run = self.replay()
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertRegex(run.stdout, r"different.py.*mismatch")
        self.assertIn("total 12", run.stderr)
        self.assertRegex(run.stdout, r"failed.py.*failed \| 7")
        self.assertRegex(run.stdout, r"later.py.*pass")

    def test_timeout_does_not_abort_remaining_checks(self):
        self.add("slow", "import time; time.sleep(60)")
        self.add("later", 'print("total 12")')
        run = self.replay("--timeout", "1")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertRegex(run.stdout, r"slow.py.*timeout")
        self.assertRegex(run.stdout, r"later.py.*pass")

    def test_missing_compiler_is_a_skip(self):
        self.add("native", "raise SystemExit(2)", 'needs = ["c++"]\nlines = ["total 12"]')
        run = self.replay(path="")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("skipped (needs c++)", run.stdout)

    def test_helpers_and_unavailable_inputs_never_count_as_passes(self):
        self.add("consumer", 'print("total 12")')
        self.add("module", "raise SystemExit(1)", 'helper = "consumer"')
        self.add("inputs", "raise SystemExit(1)", 'missing = "private CSVs"')
        run = self.replay()
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("skipped (helper for consumer.py)", run.stdout)
        self.assertIn("skipped (needs private CSVs)", run.stdout)
        self.assertEqual(run.stdout.count("| pass |"), 1)

    def test_citation_must_name_the_exact_script(self):
        self.add("short", 'print("total 12")')
        (self.notes / "Note.md").write_text("See scripts/not_short.py")
        run = self.replay("--check")
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("missing citation", run.stderr)

    def test_rejects_helper_with_no_runnable_consumer(self):
        self.add("first", "", 'helper = "second"')
        self.add("second", "", 'helper = "first"')
        run = self.replay("--check")
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("invalid consumer", run.stderr)

    def test_missing_manifest_entry_is_not_a_pass(self):
        self.add("covered", 'print("total 12")')
        (self.scripts / "forgotten.py").touch()
        run = self.replay()
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("forgotten", run.stderr)
