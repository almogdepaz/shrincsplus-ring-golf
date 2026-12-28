"""Cross-load dual payout rows for the direct warm subtotal."""
from collections import Counter
from math import comb, factorial
from random import Random


def cover(n,m):
    row = [1]
    for i in range(n):
        row = [x+(4 if i<m else 2)*y for x,y in zip(row+[0],[0]+row)]
    return row


def row(n,x):
    # x is zero beyond b=25.
    return sum(a*b for a,b in zip(cover(n,2),x))


def shared(limit,x):
    # Integral factorial convolution. At z^r use a common scale
    # (limit!)^2 and restore the coefficient by r!/(limit!)^2.
    assert len(x)==limit+1
    f = factorial(limit)
    answer = [[0]*(n+1) for n in range(limit+1)]
    for n in range(min(2,limit+1)):
        for b in range(n+1):
            for p,y in enumerate(cover(n-b,3)):
                answer[n][p] += x[b]*cover(n,2)[b]*y
    for i in range(3):
        left = [x[u+i]*2**u*(f//factorial(u)) for u in range(limit-1)]
        for v in range(limit-1):
            prices = [t*(f//factorial(v)) for t in cover(v+2-i,3)]
            for u,a in enumerate(left[:limit-1-v]):
                for p,y in enumerate(prices):
                    answer[u+v+2][p] += comb(2,i)*4**i*a*y
    for n in range(2,limit+1):
        for p,y in enumerate(answer[n]):
            result, rem = divmod(y*factorial(n-2),f*f)
            assert rem == 0
            answer[n][p] = result
    return answer


def check():
    rng = Random(2752)
    counts = Counter()
    for j in range(29):
        limit = 28-j
        def test_vector():
            return [rng.getrandbits(520) if b<=25 else 0 for b in range(limit+1)]
        r,t = test_vector(),test_vector()
        debt = shared(limit,r)
        for n in range(limit+1):
            counts["shared vectors"] += 1
            counts["shared p"] += n+1
            counts["shared triples"] += sum(n-b+1 for b in range(min(n,25)+1))
            late = row(n,t)
            for k in range(j,29-n):
                q = n+k
                if q<12:
                    continue
                cap = 7+(q>=17)+(q>=24)
                u = cover(n,2)
                correction = sum(u[b]*t[b] for b in range(min(n,cap-k)+1))
                counts["small correction"] += min(n,cap-k)+1 if k<=cap else 0
                counts["direct vectors"] += 1
                counts["direct p"] += n+1
                counts["direct triples"] += sum(n-b+1 for b in range(min(n,25)+1))
                direct = [0]*(n+1)
                for b,w in enumerate(u):
                    for p,z in enumerate(cover(n-b,3)):
                        direct[p] += r[b]*w*z
                    if k+b>cap:
                        for p,z in enumerate(cover(n,3)):
                            direct[p] += t[b]*w*z
                assert direct == [v+(late-correction)*z for v,z in zip(debt[n],cover(n,3))]
    print(counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()


def slopes():
    rng = Random(2752)
    raw, keys = set(),set()
    hot = {(r,y) for r in range(29) for y in range(29-r)}
    for r in range(29):
        for h in range(min(9,r)+1):
            u = r-h
            for y in range(29-r):
                for m in set(max(0,h-c) for c in range(7)):
                    for a in range(u+1):
                        raw.add((u,m,y,a))
                for x in range(min(9-h,u)+1):
                    keys.add((r,h,x,y))
    for r,h,x,y in sorted(keys):
        # Random test data also include plateaus, zero slopes and exact divisions.
        a = [rng.randrange(0,16) for _ in range(r-h-x+1)]
        best,den = 0,1
        for l,v in enumerate(a[1:],1):
            if (v-a[0])*den > best*(2**l-1):
                best,den = v-a[0],2**l-1
        for scale in (1,2048,2048**28):
            direct = max([0]+[scale*(v-a[0])//(2**l-1)+1
                              for l,v in enumerate(a[1:],1) if v>a[0]])
            assert direct == (scale*best//den+1 if best else 0)
    print("hot",len(hot),"slope keys per channel",len(keys),"signal coordinates per channel",len(raw))


if __name__ == "__main__":
    slopes()
