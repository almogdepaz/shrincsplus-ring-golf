"""Executable examples of the WarmDigits and WarmLanes interface statements."""
from math import comb, perm
from random import Random


def digit(w, b, i):
    return (w >> (b*i)) % (1 << b)


def check_digits(rng):
    count = 0
    for b in [8, 64, 320, 640, 1432, 1488]:
        for k in range(1, 25):
            scale = 1 << b
            bound = 1 << ((b-5)//2)
            x, y = [[rng.randrange(bound) for _ in range(k)] for _ in range(2)]
            a, c = [sum(v << (b*i) for i, v in enumerate(z)) for z in (x, y)]
            a += (scale**2-1) << (b*k)
            c += (scale**2-1) << (b*k)
            m = sum((scale-1) << (b*i) for i in range(0, k, 2))
            for i in range(k):
                z = sum(x[j]*y[i-j] for j in range(i+1))
                assert z < scale and digit(a*c, b, i) == z
                assert digit(a+c, b, i) == x[i]+y[i]
                assert digit(a & m, b, i) == (x[i] if i%2 == 0 else 0)
                assert digit(a % (scale**k), b, i) == x[i]
                assert digit(a >> (b*i), b, 0) == digit(a, b, i)
                assert digit(a << b, b, i) == (x[i-1] if i else 0)
                count += 1
    return count


def check_lanes(rng, n, s):
    a = {(d, h): rng.randrange(17) for d in range(n+1) for h in range(d+1)}
    b = {(t, i): rng.randrange(17) for t in range(n+1) for i in range(t+s+1)}
    left = a.copy()
    lane = {}
    for t in range(n+1):
        for d in range(n-t+1):
            for h in range(d+1):
                assert left[d, h] == sum(comb(t, r)*perm(h+r, r)*a[d+r, h+r]
                                          for r in range(t+1))
                for i in range(s+t+1):
                    key = d+t, h+i
                    lane[key] = lane.get(key, 0)+left[d, h]*b[t, i]
        left = {(d, h): left[d, h]+(h+1)*left[d+1, h+1]
                for d in range(n-t) for h in range(d+1)}
    for (p, y), value in lane.items():
        raw = sum(comb(j+r, r)*perm(p-u+r, r)*a[u, j+r]*b.get((p-u+r, y-j), 0)
                  for u in range(p+1) for r in range(u+1) for j in range(min(y, u-r)+1))
        assert value == raw
    assert len(lane) == sum(s+p+1 for p in range(n+1))
    return len(lane)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    rng = Random(2752)
    print('digits', check_digits(rng))
    print('lanes', sum(check_lanes(rng, n, s)
                       for n, s in [(0, 0), (4, 8), (12, 0), (15, 13), (28, 0)]))
