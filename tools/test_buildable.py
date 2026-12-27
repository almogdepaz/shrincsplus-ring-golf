"""Check local import cycles and restored table dependencies."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import d1_bundle
else:
    import d1_bundle


class BuildableTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.src = root / "src"
        self.src.mkdir()
        (root / "tables").mkdir()
        (root / "tables/EXCLUDED.csv").write_text("module\nTable\nData\n")
        (root / "tools").mkdir()
        for name in ("build.py", "buildable.py"):
            shutil.copyfile(Path(__file__).with_name(name), root / "tools" / name)
        self.cmd = [sys.executable, "-B", root / "tools/buildable.py"]

    def test_globs_belong_to_the_uniform_library(self):
        (self.src / "Root.lean").touch()
        lake = self.src.parent / "lakefile.toml"
        other = '[[lean_lib]]\nname = "Other"\n'
        uniform = '[[lean_lib]]\nname = "Uniform2754"\nsrcDir = "src"\n'
        correct = 'globs = [\n  "Root",\n]\n'
        stale = 'globs = [\n  "Removed",\n]\n'

        def check(text):
            lake.write_text(text)
            return subprocess.run([*self.cmd, "--check-globs"], capture_output=True, text=True)

        for text in (other + correct + uniform + stale, uniform + other + correct,
                     other + correct, uniform + correct + uniform + stale):
            with self.subTest(text=text):
                result = check(text)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn("Uniform2754", result.stdout)
                self.assertNotIn("Traceback", result.stderr)
        result = check(other + stale + uniform + correct)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_globs_report_first_difference_even_with_the_same_names(self):
        for name in ("A", "B"):
            (self.src / f"{name}.lean").touch()
        lake = self.src.parent / "lakefile.toml"
        header = '# libraries\n[[lean_lib]]\nname = "Uniform2754"\nglobs = [\n'
        for names, diagnostic in [
            ("BA", 'lakefile.toml:5: expected "A", got "B"'),
            ("ABB", 'lakefile.toml:7: expected ], got "B"'),
        ]:
            with self.subTest(names=names):
                lake.write_text(header + "".join(f'  "{n}",\n' for n in names) + "]\n")
                result = subprocess.run([*self.cmd, "--check-globs"], capture_output=True, text=True)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn(diagnostic, result.stdout)

    def test_d1_staging_preserves_an_earlier_library(self):
        root = self.src.parent
        other = '[[lean_lib]]\nname = "Other"\nglobs = [\n  "Keeper",\n]\n'
        uniform = '[[lean_lib]]\nname = "Uniform2754"\nglobs = [\n  "Original",\n]\n'
        (root / "lakefile.toml").write_text(other + uniform)
        out = root / "stage"
        # With no named batches the single input goes to the Rest bundle.
        with patch.multiple(d1_bundle, ROOT=root, LIGHT="", HEAVY=""):
            d1_bundle.generate(out, {"Root": "def one := 1\n"})
        self.assertEqual((out / "lakefile.toml").read_text(),
                         other + uniform.replace("Original", "Uniform2754D1BundleRest"))

    def test_cycle_with_excluded_table_is_not_buildable(self):
        (self.src / "A.lean").write_text("import B\nimport Table\n")
        (self.src / "B.lean").write_text("import C\n")
        (self.src / "C.lean").write_text("import A\n")
        result = subprocess.run([*self.cmd, "--all", "--summary"], text=True, capture_output=True)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertRegex(result.stderr, r"import cycle: (A -> B -> C -> A|B -> C -> A -> B|C -> A -> B -> C)")
        self.assertEqual(result.stdout, "")

    def test_missing_local_imports_are_not_zero_table_blockers(self):
        (self.src / "Uniform2754Roots.lean").write_text(
            "import MissingOnly\nimport Both\nimport Table\nimport Complete\n")
        (self.src / "MissingOnly.lean").write_text("import Gap\n")
        (self.src / "Both.lean").write_text("import MissingOnly\nimport Data\n")
        (self.src / "Complete.lean").write_text("import Std\n")
        roots = subprocess.check_output([*self.cmd, "--roots"], text=True)
        self.assertIn("MissingOnly: missing local imports", roots)
        self.assertIn("Both: table-blocked (1 tables); missing local imports", roots)
        summary = json.loads(subprocess.check_output([*self.cmd, "--json"]))
        self.assertEqual(summary["roots_missing_only"], 1)
        self.assertEqual(summary["roots_table_blocked"], 1)
        self.assertEqual(summary["roots_absent"], 1)
        self.assertEqual(summary["roots_buildable"], 1)

    def test_restored_table_follows_its_own_imports(self):
        def buildable():
            return subprocess.check_output([*self.cmd, "--all"], text=True).split()

        src = self.src
        (src / "Root.lean").write_text("import Table\n")
        self.assertEqual(buildable(), [])
        (src / "Table.lean").write_text("import Data\n")
        self.assertEqual(buildable(), [])
        (src / "Data.lean").write_text("import Lean\n")
        self.assertEqual(buildable(), ["Data", "Root", "Table"])
