"""Test normal ordering, simultaneous prices and a dense series schedule."""
from collections import Counter
from math import comb, factorial, perm
from random import Random


def star(a,b):
    out = Counter()
    for (u,h),x in a.items():
        for (s,t,i),y in b.items():
            for r in range(min(h,t)+1):
                out[s,u+t-r,h+i-r] += x*y*perm(h,r)*comb(t,r)
    return +out


def ordinary(a,b):
    # (1/r!) d_Y^r A times d_X^r B, with r matched by a constant term.
    left, right = Counter(), Counter()
    for (u,h),x in a.items():
        for r in range(h+1):
            left[u,h-r,r] += x*comb(h,r)
    for (s,t,i),y in b.items():
        for r in range(t+1):
            right[s,t-r,i,-r] += y*perm(t,r)
    out = Counter()
    for (u,h,r),x in left.items():
        for (s,t,i,j),y in right.items():
            if r+j == 0:
                out[s,u+t,h+i] += x*y
    return +out


def cover(n,m):
    p = [1]
    for i in range(n):
        x = 4 if i<m else 2
        p = [a+x*b for a,b in zip(p+[0],[0]+p)]
    return p


def compressed(q,k,front,back):
    n = q-k
    stride = q+1
    first = len(front)
    second = len(back)
    def index(h,i,d,j,s):
        return h+stride*(i+first*(d+(n+1)*(j+second*s)))
    bits = 128
    left = [Counter(a) for a in front]
    word = bound = 0
    for t in range(n+1):
        x = sum(val << (bits*index(h,i,d,0,0))
                for i,a in enumerate(left) for (d,h),val in a.items() if d+t<=n)
        y = sum(val << (bits*index(h,0,t,j,s))
                for j,b in enumerate(back) for (s,u,h),val in b.items() if t==u and s<=k)
        word += x*y
        bound += sum(sum(a.values()) for a in left)*sum(sum(b.values()) for b in back)
        for a in left:
            a.update({(d-1,h-1):val*h for (d,h),val in a.items() if h})
    assert bound < 1<<bits
    expected = sum(val << (bits*index(h,i,p,j,s))
                   for i,a in enumerate(front) for j,b in enumerate(back)
                   for (s,p,h),val in star(a,b).items() if s<=k and p<=n)
    assert word == expected


def check():
    rand = Random(2752)
    for q in range(2,10):
        a = {(u,h):rand.randrange(12) for u in range(q+1) for h in range(u+1)}
        b = {(s,e-s,i):rand.randrange(12) for e in range(q+1)
             for s in range(e+1) for i in range(e+1)}
        f = star(a,b)
        assert f == ordinary(a,b)
        for k in range(q+1):
            n = q-k
            compressed(q,k,[a,{x:2*z for x,z in a.items()}],
                       [b,{x:3*z for x,z in b.items()}])
            cap = q//2
            price = Counter()
            direct = 0
            hot = {(u,y):rand.randrange(17) for u in range(q+1) for y in range(u+1)}
            for j in range(k+1):
                for l,v in enumerate(cover(n,2)):
                    late = rand.randrange(10) if k+l>cap else 0
                    debt = rand.randrange(10)
                    for w,u in [(late,n),(debt,n-l)]:
                        for p,z in enumerate(cover(u,3)):
                            for s in range(k-j+1):
                                price[s,p] += v*w*z*comb(k-j,s)
                                direct += v*w*z*perm(k-j,s)*factorial(p)*sum(
                                    f[s,p,y]*hot[s+p,y] for y in range(s+p+1))
            assert direct == sum(x*price[s,p]*factorial(s)*factorial(p)*hot[s+p,y]
                                 for (s,p,y),x in f.items() if s+p<=q)
    print("tensor checks passed")


def schedule():
    totals = Counter()
    for q in range(12,29):
        for k in range(q+1):
            totals["roots"] += 1
            for s in range(k+1):
                live = k-s+min(25,q-k)
                bands = set(range(min(live,5)+1))
                bands.update(t for t,start in [(6,6),(7,11)] if live>=start)
                plain = 14+2*len(bands)
                pooled = 5+len({t.bit_count()+i for t in bands for i in range(2)})
                totals["sweeps"] += 15*plain
                for p in range(q-k+1):
                    for high in [False,True]:
                        # Low: d<=12 and e<=12. High: a=p or e=s+p.
                        d0,d1 = (0,p if p>12 else s+p-13) if high else (max(0,s+p-12),min(p,12))
                        if high and s+p<=12 or d0>d1:
                            continue
                        front = 4 if high else 13
                        rear = pooled if q>=13 and (high or s>=4) else plain
                        terms = front*rear
                        totals["vectors"] += terms
                        totals["products"] += terms*(d1-d0+1)
                        totals["digits"] += terms*(s+p+1)
    print(totals)
    for n in (8.21,15.03):
        print("serial hours",n*totals["sweeps"]/3600)
    print("product proxy hours",8.21*totals["products"]/157/3600)
    print("dot proxy hours",6.82*totals["vectors"]/16/3600)




def blocks():
    # (load, count, first lanes, rear lanes, s span, p span, t count)
    for q in range(12,29):
        for k in range(q+1):
            n = q-k
            # Low first degrees, low rear degrees. Extra first lanes only
            # for the owner-zero count choice when N crosses 12.
            for lo,hi,back in [(0,min(k,3),30),(4,min(k,12),10 if q>12 else 30)]:
                if lo<=hi:
                    top = min(n,24-lo)
                    front = 13+6*(hi+top>12 and k>0)
                    yield q,k,front,back,hi-lo+1,top+1,min(n,12-lo)+1
            if q>12:
                # High rear with all front, then low rear with high front.
                if k+n>=13:
                    yield q,k,4,10,k-max(0,13-n)+1,n+1,n-max(0,13-k)+1
                if n>=13:
                    yield q,k,4,10,min(k,12)+1,n+1,13


def packed():
    counts = Counter()
    largest = 0
    for q,k,i,j,s,p,t in blocks():
        digits = (q+1)*i*j*s*p
        largest = max(largest,digits)
        counts["rectangles"] += 1
        counts["fee_words"] += t
        counts["fee_digits"] += t*digits
        counts["output_digits"] += digits
    print(counts, "peak",largest)
    for digit in (384,512):
        fee = counts["fee_digits"]*digit*0.078751/(4*2**20)
        dot = counts["output_digits"]*2048*0.199783/(4*2**20)
        print("GMP proxy CPU h",digit,fee/3600,dot/3600,(fee+dot)/3600)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
    schedule()
    packed()
