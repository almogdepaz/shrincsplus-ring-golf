"""Count shared front lanes, trimmed p ranges and active s prefixes."""
from collections import Counter


def tiles():
    for q in range(12,29):
        for k in range(q+1):
            n=q-k
            for lo,hi,j in [(0,min(3,k),30),(4,min(k,12),10 if q>12 else 30)]:
                if hi<lo:continue
                p=min(n,24-lo)
                yield "low",7*j*(p+1)*(min(24,p+hi)+1),hi-lo+1,[min(hi,12-t)-lo+1 for t in range(min(n,12-lo)+1)]
            if q>12:
                lo=max(0,13-n)
                t0=max(0,13-k)
                yield "high rear",30*(n-t0+1)*(q+1),k-lo+1,[k-max(lo,13-t)+1 for t in range(t0,n+1)]
                if n>=13:
                    hi=min(k,12)
                    yield "high front",30*(n-12)*(q+1),hi+1,[min(12-t,hi)+1 for t in range(13)]
        if q>12:
            for s in range(q+1):
                p=q-s
                t0=max(0,13-s)
                yield "shared high",10*(p-t0+1)*(q+1),1,[1]*(p-t0+1)
                if s<=12 and p>=13:
                    yield "shared high",10*(p-12)*(q+1),1,[1]*(13-s)
        for s in range(13):
            p=min(q,24)-s
            j=10 if q>12 and s>=4 else 30
            yield "shared",6*j*(p+1)*(s+p+1),1,[1]*(13-s)


def check():
    # Enumerate all structural degree pairs, including discarded r=0
    # cases only if their p still fits the q,k truncation.
    keys = {False: set(), True: set()}
    for m in range(1,16):
        key = (7 if m&1 else 14) if m.bit_count()==3 else m
        keys[bool(m&1)].add(key)
    assert not keys[False]&keys[True]
    assert list(map(len,keys.values()))==[7,6]
    for q in range(12,29):
        for k in range(q+1):
            n = q-k
            for t in range(n+1):
                for s in range(k+1):
                    for a in range(n+1):
                        # Every r gives max(a,t) <= p <= min(a+t,n).
                        first,last = max(a,t),min(a+t,n)
                        if s+t>12:
                            start = max(0,13-k)
                            assert start<=t and 0<=k-s<k-max(0,13-t)+1
                            assert start<=first<=last<=n
                            assert max(0,13-s)<=t<=q-s
                        elif a>12:
                            assert 0<=s<=min(k,12-t)
                            assert 0<=a-min(a,t)-13+t
                            assert 13<=first<=last<=n
                        else:
                            lo,hi = (0,min(k,3)) if s<4 else (4,min(k,12))
                            p = min(n,24-lo)
                            assert lo<=s<=min(hi,12-t)
                            assert last<=p and s+last<=min(24,p+hi)
                            assert last<=min(q,24)-s
    print("degree and key checks passed")


def main():
    check()
    c=Counter()
    for title,f,w,ts in tiles():
        assert min(ts)>=1 and max(ts)<=w and w*f<=1653000
        c[title]+=sum(ts)*f
        c['out']+=f*w
        c['total']+=sum(ts)*f
        c['count']+=len(ts)
    print(c)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
