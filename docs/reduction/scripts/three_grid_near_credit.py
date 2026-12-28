"""Check the encoded near marker exclusion and the site-density bounds."""
M = 2049


def markers(r):
    # The known target prefix at 28 is translated to zero. H is the
    # transported target value just before the bit determining orientation.
    for q in range(r):
        n = 1 << q
        for h in range(0, 1 << r, 2*n):
            for x in range(n):
                yield (h + 2*n - 1 - 1024 - x) % M
                yield (h + 1024 + x) % M


def check():
    for r in range(10):
        n = 1 << r
        # Even allowing all helper bits, a unit departure cannot reuse here.
        helpers = set(range(n, 2*n))
        assert helpers.isdisjoint(markers(r))
        assert all(0 < y-t < 1024 for y in helpers for t in range(n))
    for r in range(10, 17):
        # The first post-cut helper bit is fixed. At most this many strings
        # reach a given destination out of the original 2^r possibilities.
        hits = ((1 << (r-1)) + M-1)//M
        assert hits * 1024 <= 1 << r
        if r >= 12:
            assert hits * 4096 <= 1 << r
    print('first possible reuse 38, active 1/1024, later at most 1/4096')


if __name__ == '__main__':
    check()
