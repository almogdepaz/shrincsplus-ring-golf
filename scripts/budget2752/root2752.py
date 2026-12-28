"""Root bill and fee of a lower tree, as private Uniform2753R3Bills.py root() and price()
(commit 340333559, lines 47-86 and 182-202), with the 2,752 strict row
(src/Uniform2752BridgeStrict.lean:31-38)."""

S, W, T = 2**64, 2**32, 2**144
ZA, ZN = 18446798701602677371, 18446798701602677395
HITS = 2**24//131
NS = [3199870010607987969621066592200204, 3127270784207558939199338161207618,
      3124360516055023266339040816760370, 3141662660077027915844630148661146]
SR = [11921100467, 11974504509, 11976707271, 11963683173]


def ceil(x, y):
    return -(-x // y)


def power(x, fuel, n, rounding=1):
    assert 0 <= n < 2**fuel
    y = S
    for i in reversed(range(fuel)):
        y = y*y//S + rounding
        if n >> i & 1:
            y = y*x//S + rounding
    return y


def root(b, c, count, m, left, right):
    assert 0 < c < min(len(left), len(right)) and count <= T
    lo = S - ceil((T-count)*ZN, T)
    hi = S - (T-count)*ZA//T
    e0 = ceil((m*S)**2 + lo**2 - m*S*lo, m*m*S)
    a = 2*m*S*S
    e1 = ceil(S*(a*a + a*hi**2 + hi**4), a*a)
    x, keep, q, acc = ZN, 2, W, 0
    for s in range(2, 2*c+1):
        x = x*ZN//S + 1
        n, h = (s+1)//2, s//2
        g = (x*left[n]//S + 1)*right[h]//S + 1
        if s != keep:
            continue
        keep += 1 + s//400
        if n <= 8191:
            k = power(e1, 39, n*h*h)
            factor = S + (k-S)*(m+h-1)//(m*h) + 1
            v = (power(e0, 26, n*h)*factor//S + 1)//W + 1
            if v < q:
                acc += g*(q-v)
                q = v
    r0 = ceil(acc+q*g, W)
    return [b, c, count, lo, hi, e0, e1, r0, ceil(count*ZN*r0, T*lo)]


def fee_of(r, s):
    lo, hi = 0, 65535
    while hi-lo > 1:
        mid = (lo+hi)//2
        if (r+2**40+1)*10**10 <= power(ZA, 16, mid, 0)*s:
            hi = mid
        else:
            lo = mid
    return hi


def low_fee(i, m, c, left, right):
    """Fee of lower tree i (0, 1, 2): strict index i+1, root modulus m = b+1."""
    bill = root(m-1, c, NS[i+1]*HITS, m, left, right)
    return fee_of(bill[-1], SR[i+1]), bill


if __name__ == "__main__":
    # Lower bound: children at cost one (every entry S).
    for i, (m, c) in enumerate([(124, 10611), (78, 9270), (90, 10988)]):
        flat = [S]*(c+1)
        f, bill = low_fee(i, m, c, flat, flat)
        print('tree', i, 'root-only fee (children free)', f)
