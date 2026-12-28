"""Generate the two load-18 timing probes, keeping data elaboration separate."""

from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_opening import generate, replay
from late_direct_timing import sample


def modules(deck):
    opening = generate(deck).splitlines()
    yield "LateDirectOpeningData", "\n".join(
        line for line in opening if not line.startswith("theorem ")
    ) + "\n"
    yield "LateDirectOpeningCheck", """import LateDirectOpeningData
set_option profiler true
set_option maxRecDepth 12000
set_option maxHeartbeats 100000000
namespace LateDirectOpening
""" + "\n".join(line for line in opening if line.startswith("theorem ")) + "\nend LateDirectOpening\n"
    prefix, tail = sample(deck, 64).split("theorem checked : (")
    tests = tail.split(" : List Bool).all id")[0]
    yield "LateDirectSampleData", prefix + "def tests : List Bool := " + tests + "\nend LateDirectSample\n"
    yield "LateDirectSampleCheck", """import LateDirectSampleData
set_option profiler true
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem LateDirectSample.only : LateDirectSample.tests.all id = true := by decide +kernel
"""


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    directory.mkdir(parents=True, exist_ok=True)
    for name, source in modules(replay.R.generate(verify=True)):
        path = directory / (name + ".lean")
        path.write_bytes(source.encode())
        print(sha256(path.read_bytes()).hexdigest(), " " + path.name)
