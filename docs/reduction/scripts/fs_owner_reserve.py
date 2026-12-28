"""Check owner ECALL sites, menu prefixes, two-pass charges and strict margins."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import islice
from pathlib import Path
import re

SRC = Path(__file__).resolve().parents[3]/'src'
T = 722181
BUDGET = 3744996


def image():
    source = (SRC/'SignImage2752.lean').read_text()
    def unpack(start,end,bits,expected):
        section = source.split(start)[1].split(end)[0]
        blob = b''.join(int(x,16).to_bytes(int(n)*bits//8,'little')
                        for n,items in re.findall(r'blocks '+str(bits)+r' (\d+) \[([^\]]+)\]',section)
                        for x in re.findall(r'0x[0-9a-fA-F]+',items))
        assert sha256(blob).hexdigest() == expected
        return blob
    code = unpack('def code :','def payload',32,
                  'e630c19ed85f6f5418311718c2673e8c75ec0f7f30905b6847806036c58da715')
    data = unpack('def payload :','def image',8,
                  'e7bd7fd10419f30a8eaf81206573ab6ff5a2d9e343ee070a1e657e538db42e6b')
    words = {4096+i:int.from_bytes(code[i:i+4],'little') for i in range(0,len(code),4)}
    assert len(words) == 7964
    calls = [pc for pc,x in words.items() if x & 127 == 115]
    assert all(words[pc] == 0x73 for pc in calls)
    assert [pc for pc in calls if pc >= 0x69cc] == [
        0x6b54,0x6c04,0x6c68,0x6fbc,0x70a4,0x7110,0x74bc,0x7934,0x8118,0x897c]
    assert words[0x74b8] == 0x100293  # addi x5,x0,1 (HALT)
    assert [pc for pc in calls if 0x20f0 <= pc < 0x268c] == [0x2130]
    offset = 0xffb400-0xff6000
    pairs = list(zip(data[offset:offset+1232:2],data[offset+1:offset+1232:2],strict=True))
    assert pairs == list(islice(alternating(25),616))
    return pairs


def alternating(n):
    for step in range(2*n):
        for i in range((step+1)//2):
            yield (i,step//2) if step%2 else (step//2,i)


def menu(pairs,cap,k):
    used,quarters = set(),set()
    def reads(n,t):
        # t=0 takes no entries. After s reads there are floor(s^2/4) pairs.
        return next(s for s in range(2*n+1) if (s*s)//4 >= t)
    for t in range(cap+1):
        if t:
            for side,h in enumerate(pairs[t-1]):
                assert h < k
                used.add((side,h))
                for leg,q in enumerate(pairs[h]):
                    assert q < 5
                    quarters.add((side,leg,q))
        a = reads(k,t)
        assert len(used) == a
        assert len(quarters) == reads(5,(a+1)//2)+reads(5,a//2)
    assert len(used) <= 2*k and len(quarters) <= 20


def main():
    pairs = image()
    rows = (SRC/'Uniform2752StrictSheet.lean').read_text().split('  ws := [')[1].split(']')[0]
    row = [int(x) for x in re.findall(r'\((\d+),',rows)]
    assert len(row)==16 and row[12]==1128
    caps = [7]*4+[6]*4+[8]*24+[7]*12+[11,35]
    for i,(tail,k,fee) in enumerate([([616],25,31132),([162,274],17,34612),
                                     ([162,77,211],15,45472)]):
        w = 16<<i
        limits = [9667,2319,1183]+tail
        menu(pairs,limits[-1],k)
        fixed = sum(min(w*(2<<j),2049)*(1+caps[j]) for j in range(2,46))
        append = sum((2<<j)*n for j,n in enumerate(limits[:-1]))
        first = append+w*(limits[-1]+8*(2*k+20))
        work = first+append+T
        padded = fixed+1+96
        assert padded+fee == row[i+1]
        assert first == (56890,63258,82234)[i]
        assert work <= 847545 and 16*work <= 4*BUDGET
        fail_room = row[i+1]+row[8]-padded-work
        repeat_room = row[15]+row[8]-padded-work
        assert min(fail_room,repeat_room) >= 2343
        print(w,fixed,first,append,work,fail_room,repeat_room)
    assert 16*F(39,2**36) < F(2**40+1,2**64)
    old = set(islice(alternating(2319),9667))
    new = {divmod(i,2319) for i in range(9667)}
    assert len(old)==9667 and len(old & new)==490 and len(new-old)==9177
    print('Checked both image digests, 616 pairs, 1104 menu prefixes and all margins')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main()
