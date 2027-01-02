"""Exhaustive small fields for the sharpness examples. Python 3."""
from collections import Counter
import itertools

def experiment(q,m,W,arc,cols,extra):
    """Add one word outside the arc and inspect the stream, in order."""
    p=q+1
    alphabet=[0]+list(range(m+1,p))
    enc=[dict(zip(sorted(col),alphabet,strict=True)) for col in cols]
    table=[tuple(conv.get(symbol,m) for conv,symbol in zip(enc,W[z],strict=True))
           for z in [*arc,extra]]
    if q==4 and m==2:
        print("EXAMPLE",table)
    assert sum(1<=x<=m for row in table for x in row)==m
    assert sum(x==m for x in table[-1])==m
    for use_extra in (0,1):
        block=table[:len(arc)+use_extra]
        n=len(block)
        actual=sum(count*count for col in zip(*block) for count in Counter(col).values())
        assert actual==n*(n+q)
        assert ((p-m)*actual<p*n*n)==bool(use_extra)
        if q<=8:
            assert all(sum(a==b for a,b in zip(u,v))==1
                       for u,v in itertools.combinations(block,2))
        for L in (1,3,47):
            # Two marks per entry. Read without using the planted pairing.
            start=p**5*L
            stop=(p+1)**5*L
            marks=[]
            for j,r in enumerate(itertools.chain.from_iterable(block)):
                x=start+3*j*p*L
                marks.extend((x,x+r*L+(L if r else 1)))
            assert len(marks)==len(set(marks)) and start<=min(marks)<=max(marks)<stop-p*L
            marks.sort()
            gaps=[b-a for a,b in itertools.pairwise(marks) if b-a<=p*L]
            assert [(g-1)//L for g in gaps]==list(itertools.chain.from_iterable(block))
            assert all(g==1 or g>=(m+2-use_extra)*L for g in gaps)
            assert all(g==1 or g>=2*L for g in gaps)
            if use_extra: assert gaps.count((m+1)*L)==m
    return table

def run(h,poly):
    q=1<<h
    p=q+1
    F=range(q)
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            a<<=1
            if a>=q:a^=poly
            b>>=1
        return r
    M=[[mul(a,b) for b in F] for a in F]
    assert all(len(set(M[a]))==q for a in range(1,q))
    c=min(set(F)-{x^M[x][x] for x in F})
    points=list(itertools.product(F,repeat=2))
    def form(x,y):
        return M[x][x]^M[x][y]^M[c][M[y][y]]
    def word(x,y):
        return tuple(M[x][j]^y for j in F)+(x,)
    W={z:word(*z) for z in points}
    # Every pair agrees once, by checking differences from zero.
    assert all(w.count(0)==1 for z,w in W.items() if z!=(0,0))
    for j in range(h+1):
        m=1<<j
        d=q//m
        arc=[z for z in points if form(*z)<d]
        n=(p-m)*d
        assert n==len(arc)
        cols=[Counter(t) for t in zip(*(W[z] for z in arc))]
        assert all(len(z)==p-m and set(z.values())=={d} for z in cols)
        assert p*sum(x**2 for x in cols[0].values())==n*(n+q)
        assert q*(p-m)==m*n
        assert (p-m)*n*(n+q)==p*n*n
        if n==q*q:continue
        members=set(arc)
        # The m exceptional columns change with the added word.
        occ=Counter()
        for x in points:
            if x in members:continue
            occ.update([tuple(i for i,t in enumerate(W[x]) if t not in cols[i])])
        assert all(len(s)==m for s in occ)
        assert all(sum(val for s,val in occ.items() if i in s)>0 for i in range(p))
        if m==2:
            assert len(occ)==q*p//2 and set(occ.values())=={1}
        k=n+1
        experiment(q,m,W,arc,cols,next(x for x in points if x not in arc))
        assert (p-m)*k*(k+q)<p*k*k<= (p-m+1)*k*(k+q)
        print(f"q={q:3} m={m:3} threshold={n:5} extra symbols={m} choices={len(occ)}")
    print(f"PASS GF({q})")
if __name__=="__main__":
    if not __debug__:raise SystemExit("use ordinary Python")
    for args in [(1,3),(2,7),(3,11),(4,19),(5,37),(6,67)]:
        run(*args)
