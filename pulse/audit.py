#!/usr/bin/env python3
"""Independent finite tests. Standard library only, no fixture downloads."""
from bisect import bisect_right
from itertools import product
from random import Random


def hist(p, values):
    h = [0]*p
    for v in values:
        h[v % p] += 1
    return h


def corr(p, values):
    return hist(p, (x-y for x in values for y in values))


def spectrum(p, f, B):
    return hist(p, (x-y for x in f for y in B))


def norm(z):
    return sum(t*t for t in z)


def short(p, z, b):
    assert len(z) == p
    return norm([max(0,b-t) for t in z])


def exhaust():
    n = good = irregular = 0
    for p in (2,3,4,5):
        sets = []
        for mask in range(1,1<<p):
            B = [i for i in range(p) if mask>>i & 1]
            sets.append((B,corr(p,B)))
        for f in product(range(p),repeat=p):
            left = corr(p,f)
            flat = all(len({(f[(x+h)%p]-f[x]) % p for x in range(p)}) == p
                       for h in range(1,p))
            for B,right in sets:
                n += 1
                b = len(B)
                e = sum(x*y for x,y in zip(left,right))
                z = spectrum(p,f,B)
                base = (p-1)*b*b + p*b
                assert max(z) <= p and sum(z) == p*b and norm(z) == e
                assert not flat or e == base
                if e <= base:
                    good += 1
                    irregular += int(not flat and e == base and len(B)<p and
                                     len(set(f))<p and len(set(z))>1)
                    assert short(p,z,b) <= b*(p-b)
    assert irregular
    print('PASS',n,'input pairs,',good,'pass the autocorrelation bound,',
          irregular,'nonplanar, nonconstant and attaining equality')


def sweep(p, L, k, shift, mode, seed):
    rng = Random(seed)
    W, m, H, b = 2*L-1, 2, k+2, (p-1)//2
    assert 16*k+40 <= p and L>=4
    f = [x*x % p for x in range(p)]
    mask = sorted(set(range(p))-set(f))
    B = sorted((x-shift)%p for x in mask)
    assert len(B)==b and corr(p,mask)==corr(p,B)
    z = spectrum(p,f,B)
    assert z[shift]==0 and norm(z)==(p-1)*b*b+p*b
    assert z.count(0)==1 and short(p,z,b)<=b*(p-b)
    if mode=='scramble':
        B = rng.sample(range(p),b)
        z = spectrum(p,f,B)
    pairs = [(x,y) for x in range(p) for y in B]
    loss = p//8 if mode!='sharp' else 0
    if mode=='scramble':
        erased = set(rng.sample(pairs,loss))
    else:
        erased = set(sorted(pairs,key=lambda a:(f[a[0]]-a[1]-shift-1)%p)[:loss])
    J = b-1
    K = list(range(J+1))
    seen = [0]*p
    for u,v in pairs:
        if (u,v) in erased:
            continue
        r = (f[u]-v)%p
        seen[r]+=1
        c = J+1+4*p*L + (u*p+v)*(5*p*L+1)
        x = c+v*L
        jitter = rng.randint(1,L) if mode=='scramble' else (L if r else 1)
        y = c+(f[u]+(p if f[u]<v else 0))*L+jitter
        assert x<y<=x+p*L and y-x==r*L+jitter
        K.extend((x,y))
    K.sort()
    gaps = sorted(y-x for x,y in zip(K,K[1:]))
    assert len(K)==len(set(K)) and K[-1] <= J+1+4*p*L+p*p*(5*p*L+1)
    assert sum(seen)==b*p-loss and short(p,seen,b)<=b*(p-b)+2*b*loss
    if mode=='sharp' and shift==1:
        assert 1 in gaps and 3*L in gaps and min(t for t in gaps if t>1)==3*L
    n = 0
    for width,s in [(L,0)]+[(W,s) for s in range(W)]:
        # Count components by sweeping endpoints of the union.
        C = [1+len(gaps)-bisect_right(gaps,s+i*width) for i in range(H+1)]
        x = [a-c for a,c in zip(C,C[1:])]
        for i in range(H):
            q = (s+i*width+L-1)//L
            assert seen[q]<=x[i]<=b+3*p
        V=short(H,x,b)
        assert V<=short(p,seen,b)
        y=[min(b,t) for t in x]
        T,E=sum(y),norm(y)
        assert T*T-k*E == (T-k*b)**2 + k*(m*b*b-V)
        assert T*T>k*(E+2*m*T)
        if width==W:
            factor=W+2*m
            assert max(x)<=factor*b
            cap=(max(x)+factor-1)//factor
            y=[min(cap,t) for t in x]
            assert factor*sum(y)**2 > k*(factor*norm(y)+2*m*sum(y))
        n += 1
    return n


def missing_boxes(A, p, f, L, J):
    # Read each column separately. The second probe uses the tick,
    # before evaluating any differences between observed points.
    cols = []
    for v in range(p):
        lost = 0
        for u in range(p):
            origin = J+1+4*p*L + (u*p+v)*(5*p*L+1)
            x = origin+v*L
            t = f[u] if f[u]>=v else f[u]+p
            start = origin+t*L
            lost += int(x not in A)
            lost += int(A.isdisjoint(range(start+1,start+L+1)))
        cols.append(lost)
    return sum(sorted(cols)[:(p-1)//2])


def unpaired():
    # Exhaust both individual vacancy flags at each of six sites.
    p, f, B = 3, (0,1,1), (0,1)
    pairs = [(u,v) for u in range(p) for v in B]
    e = sum(a*b for a,b in zip(corr(p,f),corr(p,B)))
    checked = 0
    for flags in product(range(4),repeat=len(pairs)):
        d = sum(x.bit_count() for x in flags)
        kept = [(u,v) for (u,v),flag in zip(pairs,flags) if not flag]
        z = hist(p,(f[u]-v for u,v in kept))
        assert len(kept) >= max(0,len(pairs)-d) and norm(z)<=e
        for m in range(1,p+1):
            if (p-m)*e < max(0,len(pairs)-d)**2:
                checked += 1
                assert z.count(0)<m
    assert checked
    print('PASS 4096 independent vacancy patterns,',checked,'strict margins')

    p = 7
    f = [u*u%p for u in range(p)]
    for r in range(p):
        B = sorted((v-r)%p for v in [3,5,6])
        assert corr(p,B)==[3,1,1,1,1,1,1]
        z = [0,3,3,4,3,4,4]
        assert spectrum(p,f,B)==z[-r:]+z[:-r]

    runs = 0
    for p in (43,59,101):
        f = [u*u%p for u in range(p)]
        b = (p-1)//2
        B = sorted((v-1)%p for v in set(range(p))-set(f))
        for L in (1,2,4,47):
            J = 9
            A = set()
            sites = []
            for u in range(p):
                for v in B:
                    h = (f[u]-v)%p
                    x = J+1+4*p*L+(u*p+v)*(5*p*L+1)+v*L
                    y = x+h*L+(1 if h==0 else L)
                    A.update((x,y))
                    sites.append((x,y))
            assert missing_boxes(A,p,f,L,J)==0
            assert missing_boxes({a+1 for a in A},p,f,L,J)>=p*b
            assert {y-x for x,y in sites}=={1}|{(i+1)*L for i in range(2,p)}
            # Single losses on different channels, plus unrelated points.
            for i in range(p//8):
                A.remove(sites[i][i%2])
            A.update(range(J+1))
            assert missing_boxes(A,p,f,L,J)==p//8
            e=(p-1)*b*b+p*b
            assert (p-2)*e < (p*b-p//8)**2
            assert len({y-x for x,y in sites if x in A and y in A})>=p-1
            runs += 1
    print('PASS 7 translations mod 7 and',runs,'tests of column totals, sharpness and translation by one')


def tolerance():
    tested = 0
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,71,83,101):
        f = [u*u%p for u in range(p)]
        h = hist(p,f)
        b = (p-1)//2
        for t in range(1,p):
            costs = [(h[v],h[(v+t)%p]) for v in range(p)]
            assert sum((2-a)*(2-c) for a,c in costs)==p-1
            U = {v for v,(a,c) in enumerate(costs) if max(a,c)<2}
            V = {v for v,(a,c) in enumerate(costs) if not a*c}
            assert U<=V and len(U)<=b<=len(V)
            B = U | set(sorted(V-U)[:b-len(U)])
            assert sum(sum(costs[v]) for v in B)==b
            assert sum(sorted(a+c for a,c in costs)[:b])==b
            tested += 1
        if p<43:
            continue
        B = sorted(range(p),key=lambda v:h[(v+1)%p]+h[(v+2)%p])[:b]
        for L in (1,4,47):
            A = set()
            for u in range(p):
                for v in B:
                    x = 1+4*p*L + (u*p+v)*(5*p*L+1)+v*L
                    r = (f[u]-v)%p
                    if r not in (1,2):
                        A.add(x)
                    A.add(x+r*L+(L if r else 1))
            assert missing_boxes(A,p,f,L,0)==b
            assert all(x+d not in A for x in A for d in range(2,4*L))
    print('PASS',tested,'nonzero shifts, exact vacancy thresholds and first failing records')


if __name__ == '__main__':
    exhaust()
    tolerance()
    unpaired()
    n = t = 0
    for p,k in [(59,1),(73,2),(89,3),(107,4),(137,6)]:
        for L in (4,11,47):
            for d in (0,1,2,k+1,p-1):
                for mode in ('sharp','targeted','scramble'):
                    t += 1
                    n += sweep(p,L,k,d,mode,314159*t)
    print('PASS',t,'finite sweeps,',n,'physical grids, targeted and scrambled losses, sharp gap')
