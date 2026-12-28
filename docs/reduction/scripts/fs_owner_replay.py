"""Test the proposed signer on synthetic visits and the integer verifier."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
from struct import pack
import sys
from tempfile import TemporaryFile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(HERE), str(ROOT / "tools")]
from fs_owner_layout import LOG, STOPS, assemble, slots
import Uniform2754WorkerThreeSignerVisit as visit
from check_verifier_image import Model


class Proposed(slots.Image):
    code, labels = assemble(True)

    def __init__(self, source):
        super().__init__(source)
        self.ops = self.code
        assert sha256(pack("<8006I", *self.ops)).hexdigest() == (
            "955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5"
        )


class Reference(Model):
    def ask(self, request):
        self.log.append(request)
        return visit.table(request)


def issue(src):
    kg = (ROOT / "src/KeygenImage2752.lean").read_text()
    with TemporaryFile() as top, TemporaryFile() as common:
        key, root = visit.keygen(kg, top)
        for which in (0, 1):
            with patch.object(slots, "Image", Proposed):
                sig, _, ticket = visit.sign(src, which, top, common)
            model = Reference()
            assert model.run(slots.little(visit.MESSAGES[which], 32), slots.little(sig, 2752), key)
            assert len(model.log) == 2257 and model.log[0] == ticket and model.log[-3:] == root
            needed = Counter(slots.little(x, 64) for x in model.log[1:-3])
            common.seek(0)
            while packet := common.read(64):
                if packet in needed:
                    needed[packet] -= 1
                    if not needed[packet]:
                        del needed[packet]
            assert not needed
            print("reference accepted", which, "calls", len(model.log), flush=True)


def scan(src):
    # Supply a synthetic selected top at the real key-search return.
    vm = Proposed(src)
    vm.x[2] = slots.ROM
    vm.put(0, visit.SECRET, 32)
    vm.put(48, visit.MESSAGES[0], 32)
    vm.run(4096, 0x5808)

    def entry(j):
        return 0xc0000+32*j

    for j in range(2, 824):
        vm.put(entry(j), visit.TOP[j-2] if j < 4 else visit.NODE, 16)
        if j < 412:
            vm.put(entry(j)+16, entry(2*j)+(entry(2*j+1) << 32))
    vm.x[17:19] = entry(2), entry(3)
    vm.x[10] = 1
    vm.run(0x1010, visit.SCAN, reply=visit.table)
    assert vm.get(LOG) == 0
    # The six callback exits in address order are HT0, HT1, HT2, owner heights 4..6.
    stop = (STOPS[2], STOPS[1], STOPS[0], *STOPS[3:])

    def run(events, start=0):
        trial = visit.clone(vm)
        trial.x[25] = start
        paid, logged = [], []
        for i, (loc, stage) in enumerate(events, start):
            blocked = any(loc[3-min(f, 3):] == old[3-min(f, 3):] for old, f in paid)
            assert blocked == (stage is None)
            trial.run(visit.SCAN, visit.SCAN+4)
            replies = []

            def reply(q):
                replies.append(q)
                return visit.digest(loc, i % 2)

            end = trial.run(visit.SCAN+4, (visit.HALT, visit.SCAN, 0x1b48), reply=reply)
            assert replies == [3 + ((visit.START+i) % visit.PERIOD << 64)
                               + (visit.MESSAGES[0] << 192)]
            assert (end == 0x1b48) == (not blocked)
            if not blocked:
                paid.append((loc, stage))
                p = sum(x << bit for x, bit in zip(loc, (0, 9, 19, 28)))
                assert trial.get(4320) == p
                if stage == 2:
                    logged.append(2*(p >> 9))
                if stage >= 3:
                    assert trial.get(4376) == stage+1
                    logged.append(2*p+1)
                # Resume when callback status 4 is in x10 and the tree restored x3.
                trial.x[3] = 0xb2000 if stage < 3 else 0x100000
                trial.put(trial.x[3], visit.JOIN[stage])
                trial.x[10] = 4
                end = trial.run(stop[stage], (visit.HALT, visit.SCAN))
            assert trial.get(slots.STATE+8) == len(paid)
            assert trial.get(LOG) == len(logged)
            assert [trial.get(LOG+8*(j+1)) for j in range(len(logged))] == logged
            if len(paid) == 26 or i+1 == 1 << 25:
                visit.check_exit(trial, end)
                assert i+1 == start+len(events)
            else:
                assert end == visit.SCAN and trial.x[25] == i+1

    a = (1, 4, 8, 0)
    b = (2, 4, 8, 0)
    c = (2, 5, 8, 0)
    d = (2, 960, 9, 0)
    e = (2, 960, 9, 411)
    run([(a, 3), (a, None), (b, 2), (a, None), (b, None), (c, 1), (d, 4),
         (d, None), ((3, 960, 9, 0), 0), (c, None), (e, 5), (e, None)])
    run([((j, 4, 8, 0), 3) for j in range(26)])
    run([((1, j, 8, 0), 2) for j in range(26)])
    for stage, loc in enumerate([a, a, a, a, d, e]):
        run([(loc, stage), (loc, None)], (1 << 25)-2)
        run([(loc, stage)], (1 << 25)-1)
    print("six local exits, mixed exclusions, 26 paid slots and final salt passed", flush=True)


if __name__ == "__main__":
    if not __debug__ or sys.argv[1:] not in ([], ["--scan-only"]):
        raise SystemExit("Run with assertions enabled and optionally --scan-only")
    source = (ROOT / "src/SignImage2752.lean").read_text()
    scan(source)
    if len(sys.argv) == 1:
        issue(source)
