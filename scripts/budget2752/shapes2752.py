"""The 2,752 lower trees, transcribed from src/Uniform2752Trees.lean (def ht0, ht1, ht2).
A shape is ('leaf', n) or ('join', m, n, t, a, b): modulus m, child width n, output width t."""


def leaf(n):
    return ('leaf', n)


def out(p):
    return p[1] if p[0] == 'leaf' else p[3]


def full(p, t):
    return ('join', 1, out(p), t, p, p)


def level(p, m, t, q=None):
    return ('join', m, out(p), t, p, p if q is None else q)


def _ht0():
    a = full(leaf(8), 64); b = level(a, 16, 74); c = level(b, 16, 129); d = level(c, 32, 293)
    e = level(d, 128, 448); f = level(e, 128, 1214); g = level(f, 512, 2430); h = level(g, 512, 10611)
    return level(h, 124, 898520)


def _ht1():
    base = full(leaf(3), 9); a = full(base, 69); b = level(a, 16, 81)
    nxt = lambda p: level(level(level(p, 17, 140), 32, 344), 131, 627)
    c = nxt(b); short = nxt(full(base, 81))
    d = level(c, 256, 1185); e = level(d, 512, 2283); f = level(e, 512, 9270)
    g = level(c, 256, 1185, short); h = level(d, 512, 2283, g)
    return level(f, 78, 1090041, level(e, 512, 9270, h))


def _ht2():
    a = full(leaf(8), 64); b = level(a, 8, 105); c = level(b, 32, 135); d = level(c, 32, 293)
    e = level(d, 120, 458); f = level(e, 128, 1237); g = level(f, 512, 2482); h = level(g, 512, 10988)
    return level(h, 90, 1328199)


HT = [_ht0(), _ht1(), _ht2()]


def reads(t):
    """All child reads: 2 n per join."""
    return 0 if t[0] == 'leaf' else 2*t[2]+reads(t[4])+reads(t[5])


def leaves(t):
    return 1 if t[0] == 'leaf' else leaves(t[4])+leaves(t[5])


def joins(t):
    return 0 if t[0] == 'leaf' else 1+joins(t[4])+joins(t[5])


def charged(t):
    return 0 if t[0] == 'leaf' else (t[1] != 1)+charged(t[4])+charged(t[5])


def valid(t):
    if t[0] == 'leaf':
        return t[1] > 0
    m, n, tt, a, b = t[1:]
    return (m > 0 and out(a) == n and out(b) == n and n <= 10988 and (m != 1 or tt <= n*n)
            and valid(a) and valid(b))


if __name__ == "__main__":
    for i, t in enumerate(HT):
        print(i, 'valid', valid(t), 'leaves', leaves(t), 'joins', joins(t), 'charged', charged(t),
              'reads', reads(t), 'hard(2x reads)', 2*reads(t))
