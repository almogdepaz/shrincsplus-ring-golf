"""Assemble the proposed log and caps in memory. Leave installed images alone."""

from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from struct import pack
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(HERE), str(ROOT / "generators")]
import Uniform2754WorkerThreeSignerSlots as slots
import ht3_image_2752 as ht
import owner_image_2752 as owner
import sign_image_2752 as sign

LOG = 0x58200
STOPS = (0x3da8, 0x48bc, 0x53c0, 0x7bc8, 0x83ac, 0x8c10)


def extra(a):
    a.label('logcheck')
    a.bne(6, 0, 'loghit')
    a.li(5, 0x58200)
    a.ld(6, 5)
    a.beq(6, 0, 'logend')
    a.slli(7, 12, 28)
    a.slli(21, 13, 19)
    a.or_(7, 7, 21)
    a.slli(21, 16, 9)
    a.or_(7, 7, 21)
    a.li(21, 4096)
    a.ld(21, 21, 64)
    a.andi(21, 21, 511)
    a.or_(7, 7, 21)
    a.srli(21, 7, 9)
    a.slli(21, 21, 1)
    a.slli(7, 7, 1)
    a.ori(7, 7, 1)
    a.label('logloop')
    a.ld(22, 5, 8)
    a.beq(22, 21, 'loghit')
    a.beq(22, 7, 'loghit')
    a.addi(5, 5, 8)
    a.addi(6, 6, -1)
    a.bne(6, 0, 'logloop')
    a.label('logend')
    a.jump('go_pay')
    a.label('loghit')
    a.jump('restore_target')
    a.label('logbranch')
    a.ld(7, 2, 4320-sign.STATE)
    a.srli(7, 7, 9)
    a.slli(7, 7, 1)
    a.jump('logput')
    a.label('logowner')
    a.ld(7, 2, 4320-sign.STATE)
    a.slli(7, 7, 1)
    a.ori(7, 7, 1)
    a.label('logput')
    a.li(5, 0x58200)
    a.ld(6, 5)
    a.addi(6, 6, 1)
    a.sd(6, 5)
    a.slli(6, 6, 3)
    a.add(5, 5, 6)
    a.sd(7, 5)
    a.jump('retry')


def assemble(retry):
    old = owner.profile
    rows = list(ht.ROWS)
    rows[0] = ((2, 124, 1100000), (4, 512, 11800), (8, 512, 2540), *rows[0][3:])

    def profile(h):
        return [(128, 12250), (512, 2640), (512, 1250), *old(h)[3:]]

    class Tree(ht.Asm):
        def beq(self, left, right, to):
            if retry and (left, right, to) == (9, 0, "return"):
                to = "miss"
            self.__getattr__("beq")(left, right, to)

    a = ht.Asm()
    with patch.object(ht, "ROWS", rows), patch.object(owner, "profile", profile), \
            patch.object(owner, "OFFERS", 1150000), patch.object(ht, "Asm", Tree), \
            patch.object(owner, "Asm", Tree):
        for part in (sign.startup, sign.attached, sign.shared, sign.ring, sign.menu, sign.owners):
            part(a)
    assert a.pc == 0x8c70-4096
    a.labels["go_pay"] = 0x13c0-4096
    changes = {0x13bc: "logcheck", 0x1f84: "logbranch", 0x71a0: "logowner",
               0x7258: "logowner", 0x7310: "logowner"}
    for i, (p, label, jump) in enumerate(a.fixups):
        if p+4096 in changes:
            assert label == ("retry" if jump else "restore_target")
            a.words[p//4] = 0x6f
            a.fixups[i] = (p, changes.pop(p+4096), True)
    assert not changes
    extra(a)
    return a.finish(), {k: v+4096 for k, v in a.labels.items()}


def exercise(vm, labels):
    def test(x, kind, n, p, skip):
        vm.reset()
        vm.put(LOG, n)
        vm.put(4320, x)
        for i in range(n):
            vm.put(LOG+8+8*i, (1 << 37)+2*i)
        vm.run(labels[kind], labels["retry"])
        assert vm.get(LOG) == n+1
        assert vm.get(LOG+8+8*n) == (x*2+1 if kind == "logowner" else (x >> 9)*2)
        vm.reset()
        vm.put(4160, p % 512)
        vm.x[16] = p >> 9 & 1023
        vm.x[13] = p >> 19 & 511
        vm.x[12] = p >> 28
        x0 = vm.x[:]
        r = vm.run(0x13bc, (0x13c0, 0x1220), limit=180)
        assert r == (0x1220 if skip else 0x13c0)
        assert all(a == b or i in (5, 6, 7, 21, 22)
                   for i, (a, b) in enumerate(zip(x0, vm.x)))

    for n in range(26):
        for x in (0, (411 << 28)+(511 << 19)+(991 << 9)+511, 1 << 28):
            for kind in ("logowner", "logbranch"):
                for d in (0, 1, 511, 512, 1 << 19, 1 << 28):
                    test(x, kind, n, x ^ d, d == 0 or (kind == "logbranch" and d < 512))
    print("log tests", 26*3*2*6)


def old_loss():
    for w, extra_rows, coeff in [
        (16, [616, 25, 5], 7+8*4),
        (32, [162, 274, 17, 5], 7+8+16//8),
        (64, [162, 77, 211, 15, 5], 7+8+16//2+32//8),
    ]:
        rows = [9667, 2319, 1183, *extra_rows]
        count = sum((1 << i)*n*(n-1)*(8 if i >= len(rows)-2 else 1)
                    for i, n in enumerate(rows))
        loss = Q(coeff*1023, 2**46)+Q(2**36, 2**119)
        assert count < 2**36 and loss < Q(1, 10000)
        print("old owner", w, "pairs", count, "loss bound", float(loss))
    assert all(128070*c*n <= 2**144 for c, n in zip(sign.CT, sign.NX))


def main():
    old_loss()
    src = (ROOT / "src/SignImage2752.lean").read_text()
    for retry in (False, True):
        vm = slots.Image(src)
        ops, labels = assemble(retry)
        assert len(ops) == 8006 and sign.data() == vm.mem[slots.ROM:]
        assert sum(x != y for x, y in zip(ops, vm.ops)) == (54 if retry else 48)
        assert ([i for i, w in enumerate(ops) if w == 115] ==
                [i for i, w in enumerate(vm.ops) if w == 115])
        vm.ops = ops
        for start in STOPS:
            vm.reset()
            vm.x[10] = 4
            vm.x[3] = 0x100000
            vm.put(0x100000, 123456)
            assert vm.run(start, 123456) == 123456
            assert vm.x[10] == (0 if retry else 4)
        print("retry", retry, "code", sha256(pack("<8006I", *ops)).hexdigest())
        if retry:
            exercise(vm, labels)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
