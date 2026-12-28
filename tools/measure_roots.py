"""Measure roots in order under lake env, sharing only this run's local cache."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import build


def measure(targets):
    # A fresh checker process resets the Linux child RSS high-water mark.
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "metrics.json"
        subprocess.run([sys.executable, build.__file__, "--timings-json", path, *targets],
                       check=True)
        return json.loads(path.read_text())


def report(line):
    print(line, flush=True)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as f:
            print(line, file=f)


def main(roots):
    if not roots:
        sys.exit("usage: lake env python3 tools/measure_roots.py ROOT ...")
    if build.OUT.exists():
        sys.exit("Use a clean checkout without .build/ for comparable measurements.")
    report("### Local Lean timings (shared cache, in table order)\n")
    report("| Root | Root wall (s) | Root peak RSS (KiB) | New dependencies / reused | "
           "Dependency wall (s) | Dependency peak RSS (KiB) |")
    report("|---|---:|---:|---:|---:|---:|")
    for root in roots:
        imports = build.header_imports(build.src_path(root).read_text())
        local = [name for name in imports if build.src_path(name).is_file()]
        if not local:
            sys.exit(f"{root}: expected local imports to measure")
        deps = measure(local)
        result = measure([root])
        if result["compiled"] != [root]:
            sys.exit(f"{root}: expected only the root to compile, got {result['compiled']}")
        report(f"| {root} | {result['wall_seconds']:.2f} | {result['peak_child_kib'] or '—'} | "
               f"{len(deps['compiled'])} / {deps['cache_hits']} | {deps['wall_seconds']:.2f} | "
               f"{deps['peak_child_kib'] or '—'} |")
    report("\nRSS is the largest child peak per invocation, not combined memory. "
           "A dash means no compilation or no Linux RSS measurement.")


if __name__ == "__main__":
    main(sys.argv[1:])
