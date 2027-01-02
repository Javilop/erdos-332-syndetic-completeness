#!/usr/bin/env python3
"""Finite controls for Flux. Independent of Lean and of the replay driver."""
from bisect import bisect_right
from itertools import product, pairwise
from math import comb


def paint_runs(S,t):
    ink = {i for x in S for i in range(2*x,2*(x+t)+1)}
    # Count left boundaries here, versus right boundaries in Lean.
    return sum(i-1 not in ink for i in ink)


def read(S,s,L,H):
    c = [paint_runs(S,s+i*L) for i in range(H+1)]
    return [l-r for l,r in pairwise(c)]


def events(S,s,L,H):
    return tuple(frozenset(x for x,y in pairwise(sorted(S))
                  if s+i*L < y-x <= s+(i+1)*L) for i in range(H))


def depth(S,D):
    # Minimal cutoff after which every interval of diameter D has at most two marks.
    return max((x+1 for x in S if sum(x<=y<=x+D for y in S)>=3),default=0)


def words():
    n=8
    words=[frozenset(i for i in range(n) if z>>i&1) for z in range(1<<n)]
    pairs=[(i,j,len(S^T)) for i,S in enumerate(words) for j,T in enumerate(words)]
    trials=changes=0
    attained=False
    for L in range(1,5):
        for s in range(L):
            for H in range(1,(n+L-1)//L+1):
                D=s+H*L
                rows=[]
                for S in words:
                    M=read(S,s,L,H)
                    X=events(S,s,L,H)
                    assert M==[len(q) for q in X]
                    assert paint_runs(S,0)==len(S) and sum(M)<=max(0,len(S)-1)
                    assert len(set().union(*X))==sum(M)
                    rows.append((M,X,depth(S,2*D)))
                    trials+=1
                for a,b,e in pairs:
                    M,X,B=rows[a]
                    N,Y,_=rows[b]
                    gone=sum(len(x-y) for x,y in zip(X,Y))
                    deficit=sum(max(0,x-y) for x,y in zip(M,N))
                    assert deficit<=gone<=min(2*e,B+e)
                    if e>0 and deficit==2*e:
                        attained=True
                    changes+=1
    assert attained
    print('PASS',trials,'grid versus adjacent-gap profiles,',changes,
          'ordered comparisons, both charging bounds and factor two attained')


def margin(y,m,k):
    T=sum(y)
    return T*T-(len(y)-m)*sum(j*j for j in y)-2*k*m*T


def energies():
    cases=accepted=0
    for H in range(1,7):
        for x in product(range(5),repeat=H):
            for b in range(1,5):
                y=[min(b,i) for i in x]
                assert sum(y)+sum(max(0,b-i) for i in x)==H*b
                small=sorted(y)
                E=sum(i*i for i in y)
                T=sum(y)
                for m in range(1,H+1):
                    for k in range(min(2,H-m)+1):
                        valid=T*T>(H-m)*E+2*k*m*T
                        assert not (T>(H-m)*b+2*k*m) or valid
                        if valid:
                            # Sorting is an independent way to check *all* m-subsets.
                            assert small[m-1]>k
                            accepted+=1
                        cases+=1
    assert margin([0,1,1],1,0)==0
    # A non-strict inequality would pass despite the empty first cell.
    assert margin([0,5,5],2,1)>0 and margin([0,5,5],1,1)<0
    print('PASS',cases,'energy tests,',accepted,'strict successes and boundary controls')


def single_score():
    total=success=0
    for H in range(1,6):
        for x in product((0,1,2,7,23),repeat=H):
            for m in range(1,H+1):
                k=H-m
                for L in (1,3,47):
                    C=L+2*m
                    a=(max(x)+C-1)//C
                    assert max(x)<=C*a and (not a or max(x)>C*(a-1))
                    u=[min(a,i) for i in x]
                    T=sum(u)
                    E=sum(i*i for i in u)
                    ok=C*T*T>k*(C*E+2*m*T)
                    if ok:
                        assert sorted(x)[m-1]*C>k
                        success+=1
                    for b in (a, a+1, 5*a+2, max(x)):
                        v=[min(b,i) for i in x]
                        assert sum(v)<=C*T
                        assert E*sum(v)**2<=sum(i*i for i in v)*T*T
                        assert margin(v,m,k)<=0 or ok
                    total+=1
    print('PASS',total,'single-score tests,',success,'strict successes')


def islands():
    # Build three groups of five isolated pairs, one group per distance.
    right={d:{20*(5*(d-1)+i)+d for i in range(5)} for d in (1,2,3)}
    S={x for d in right for y in right[d] for x in (y-d,y)}
    assert len(S)==30 and depth(S,6)==0
    assert read(S,0,1,3)==[5,5,5]
    for d in right:
        T=S-right[d]
        z=read(T,0,1,3)
        assert sorted(z)==[0,5,5] and z[d-1]==0
        assert margin(z,2,1)==10 and not any(x+d in T for x in T)
    assert comb(3,1)==len(right)
    print('PASS three different erasures, identical aggregate statistics and no common offset')


def arcs():
    # Exact rational-grid comparisons of open and closed endpoints.
    close=0
    for denom in (16,32,63,499,500):
        for x in range(-2*denom,2*denom+1):
            a=7*denom < 16*(x%denom) < 9*denom
            b=any(abs(16*(x-w*denom)-8*denom)<denom for w in range(-4,5))
            assert a==b
            close+=1
    q=(2,8,512)
    for r in ((32,16,2),(11,11,1),(18,3,3)):
        for y in range(32):
            for n in range(q[0],551):
                d=min(n*y%32,(-n*y)%32)
                assert (d<r[bisect_right(q,n)-1])==all(d<t for a,t in zip(q,r) if a<=n)
                close+=1
    print('PASS',close,'open-arc and current-epoch checks')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    words()
    energies()
    single_score()
    islands()
    arcs()
