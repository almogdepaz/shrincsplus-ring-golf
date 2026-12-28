"""Count reusable radius-two direct passes and compare shared residual indexing."""
import argparse
from collections import Counter,defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeMenuGuide as g


def shared(q,slot,far,fresh,big):
    def signature(pad):
        return [(max(a,pad*b),max(c,pad*d))
                for a,b,c,d in g.menu(slot,far,2).values()]
    high = max(104,32+6*(q-1))
    low = 104 if slot>=8 else 170
    if slot>=8 and not fresh and signature(high if big else low)==signature(12):
        return True
    return q>12 and not big and signature(low)==signature(high)


def inventory(q,big):
    roots = defaultdict(set)
    def record(slot,far,cap,fresh=False):
        if cap>0:
            roots[slot,far,fresh].add(cap)
    for d in range(4):
        for w in [512,256]:
            for k in range(q+1):
                record(d,w==256,w-g.window(q,7-d,w)-2*q-k*((2<<d)-2))
    for i in [1,2,3]:
        record(4+i,False,g.invoice(q,29+i,q))
    for i in range(4):
        cap = min(g.invoice(q,33+i,n) for n in range(q+1))
        record(8+i,False,cap,True)
        if i<3:
            record(8+i,False,cap)
        if i>=2:
            for h in [0,1,2,3,4,5,10,11]:
                record(8+i,False,min(g.invoice(q,33+i,n) for n in range(h+1)),True)
    totals=Counter()
    for (slot,far,fresh),caps in roots.items():
        before=totals.copy()
        levels=sorted(g.menu(slot,far,2))
        assert len({c%2 for c in caps})==1
        top=max(caps)
        for c in caps:
            assert top-2*((top-c)//2)==c
        D=q if big else 12
        def visit(i,r):
            if r<=0 or i<0 or (i,r) in seen:return
            assert (top-r)%2==0 and 0<r<=top
            h=levels[i]
            a=g.code(q,slot,h,r)
            if a==0:return
            seen.add((i,r))
            if a==1:
                for v in levels[:i+1]:
                    index=v//2-1
                    assert r-2-2*index==r-v
                    visit(i,r-v)
                return
            assert a==2
            m=min(D,(r+h-1)//h)
            for j in range(m+1):
                index=(top-r+j*h)//2
                assert top-2*index==r-j*h
                visit(i-1,r-j*h)

        name='rear' if slot>=8 else 'front'
        totals[name+' roots']+=len(caps)
        totals[name+' passes']+=1
        seen=set()
        for c in sorted(caps):
            visit(len(levels)-1,c)
        totals[name+' states']+=len(seen)
        for i,r in seen:
            h=levels[i]
            a=g.code(q,slot,h,r)
            terms=i+1 if a==1 else 1+min(D,(r+h-1)//h)
            totals[name+' terms']+=terms
            totals[name+' bits']+=terms*(D+1)**(3 if slot>=8 else 2)*((53 if slot>=8 else 51)*D+4)
        for c in caps:
            seen=set()
            visit(len(levels)-1,c)
            totals[name+' separate']+=len(seen)
        if not shared(q,slot,far,fresh,big):
            for key in ['passes','states','terms','bits']:
                totals['merged '+name+' '+key]+=totals[name+' '+key]-before[name+' '+key]
    return totals


def selected():
    import Uniform2754WorkerThreeMenuRows as menu
    mask = (1<<1024)-1
    def index(n,s,h):
        return 1024*((20*n+s)*20+h)
    def factor(slot,pad,fresh):
        cap = min(g.invoice(28,25+slot,n) for n in range(29))
        fields = menu.cook(28,slot,False,2,pad,fresh,cap)
        return sum(x<<index(n,s,h) for (n,s,h),x in fields.items() if n<20 and s<=4)
    for big,pad in enumerate((104,194)):
        p = 1
        for slot in reversed(range(8,12)):
            z = p&mask
            f = factor(slot,pad,True) if z else 0
            a = factor(slot,pad,False) if p>z else 0
            p = (z*f+(p-z)*a)&((1<<index(20,0,0))-1)
        table = menu.rear(28,15,28,2,bool(big))
        for n in range(20):
            for h in range(n+1):
                assert table[n,4,h] == (p>>index(n,4,h))&mask
        print("checked rear",pad,210,flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selected",action="store_true")
    if parser.parse_args().selected:
        selected()
    totals=Counter()
    for q in range(12,29):
        for big in range(1+(q>12)):
            totals+=inventory(q,big)
    for name in ("front","rear"):
        print(name)
        for key in ("roots","separate","passes","states","terms","bits"):
            k=name+" "+key
            print(key,totals[k],totals.get("merged "+k,""))
