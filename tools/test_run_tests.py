"""Exercise the CI runner in a small, isolated tools/ tree."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class RunnerTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.tools = self.root / "tools"
        self.tools.mkdir()
        shutil.copyfile(Path(__file__).with_name("run_tests.py"), self.tools / "run_tests.py")

    def invoke(self, *args):
        return subprocess.run([sys.executable, "-B", "-m", *args], cwd=self.root,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                              timeout=30)

    def test_same_cases_as_discovery_and_failure_not_masked(self):
        for name in ("a", "b", "c"):
            (self.tools / f"test_{name}.py").write_text(
                "import unittest\n"
                "class Example(unittest.TestCase):\n"
                f"    def test_{name}(self):\n"
                f"        self.assertNotEqual({name!r}, 'b', 'deliberate failure')\n"
            )
        serial = self.invoke("unittest", "discover", "-s", "tools", "-v")
        parallel = self.invoke("tools.run_tests")
        self.assertEqual(serial.returncode, 1, serial.stdout)
        self.assertEqual(parallel.returncode, 1, parallel.stdout)
        self.assertIn("deliberate failure", parallel.stdout)

        def cases(result):
            return sorted(s for s in result.stdout.splitlines() if s.startswith("test_"))

        self.assertEqual(len(cases(serial)), 3)
        self.assertEqual(cases(parallel), cases(serial))
        (self.tools / "test_b.py").unlink()
        passed = self.invoke("tools.run_tests")
        self.assertEqual(passed.returncode, 0, passed.stdout)
        self.assertEqual(len(cases(passed)), 2)

    def test_discovery_error_is_visible(self):
        (self.tools / "test_bad.py").write_text("raise ImportError('broken import')\n")
        (self.tools / "test_good.py").write_text(
            "import unittest\nclass Example(unittest.TestCase):\n    def test_good(self): pass\n"
        )
        result = self.invoke("tools.run_tests")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("broken import", result.stdout)
        self.assertIn("test_good (", result.stdout)

    def test_empty_discovery_fails(self):
        result = self.invoke("tools.run_tests")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("No tooling tests discovered", result.stdout)
