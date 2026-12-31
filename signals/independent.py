"""Independent finite checks of the count identities and the parity improvement.
The first algorithm uses no input differences. Python 3.10+, standard library.
"""
from fractions import Fraction as Q
from itertools import combinations
from bisect import bisect_right


def pulse_energy(a, h):
    # At time n count all x with x <= n < x+h.
    events = {}
    for x in a:
        events[x] = events.get(x, 0) + 1
        events[x+h] = events.get(x+h, 0) - 1
    e = cnt = last = 0
    for t, dx in sorted(events.items()):
        e += (t-last) * cnt**2
        last, cnt = t, cnt+dx
    assert cnt == 0
    return e


def from_counts(a, h):
    e = pulse_energy(a, h)
    z = pulse_energy(a, h+1) - e
    area = sum(pulse_energy(a, i) for i in range(1, h+1))
    return z, h*z-e, 2*area+h*h*z-(2*h+1)*e


def from_pairs(a, h):
    ds = [y-x for x,y in combinations(a, 2) if y-x <= h]
    return len(a)+2*len(ds), 2*sum(ds), 2*sum(d*d for d in ds)


def linear(a, h):
    # One sweep over an already sorted set. No enumeration of pairs.
    j = s = t = r = x = y = 0
    for i,b in enumerate(a):
        while j < i and a[j]+h < b:
            s -= a[j]
            t -= a[j]**2
            j += 1
        n = i-j
        r += n
        x += n*b-s
        y += n*b*b+t-2*b*s
        s += b
        t += b*b
    return len(a)+2*r, 2*x, 2*y


def histograms():
    cnt = 0
    for ell in range(1, 13):
        for a in combinations(range(12), ell):
            for h in sorted({0, 1, ell, ell-1, ell+1, 13}):
                assert from_counts(a,h) == from_pairs(a,h) == linear(a,h)
                cnt += 1
    # Distinct short-distance supports, identical observations.
    a,b = (0,1,20,25,40,46,60,80),(0,2,20,23,40,47,60,80)
    for c in [a,b]:
        assert from_counts(c,8) == (14,24,124)
        assert [pulse_energy(c,h) for h in (8,9)] == [88,102]
        assert sum(pulse_energy(c,h) for h in range(9)) == 362
    print("PASS", cnt, "histograms including truncated and boundary cases, plus a collision")


def actual_node(a, b, j, floor):
    # integer j means the centre is j/2
    w, v = 2*b-j, j-2*a
    assert 0 < w and v >= 0
    k = (max(b,floor)+1)//(2*(w+v))+1
    ds = ([a]*w+[b]*v)*k
    n = 2*len(ds)
    u = []
    for i,d in enumerate(ds):
        x = i*(3*n+1)
        u.extend([x, x+(d or n+1)])
    z,s,t = from_counts(u,n)
    assert z <= 2*n and n > floor and 2*s == j*n
    return Q(4*t,n) - Q(4*s*s,n*n) + 1


def paths():
    # For each finite pattern between 0 and H, the affine envelope between
    # consecutive available points is the minimum second moment.
    tests = nodes = 0
    for h in range(1,13):
        for mask in range(1<<(h-1)):
            a = [0]+[k for k in range(1,h) if mask >> (k-1) & 1]+[h]
            m = max(y-x for x,y in zip(a,a[1:]))
            path = [0]+list(range(1 if m%2 == 0 else 2,2*h,2))+[2*h]
            assert all(0 < t-s <= 2 for s,t in zip(path,path[1:]))
            costs = []
            for j in path[:-1]:
                i = bisect_right(a,j//2)
                x,y = a[i-1:i+1]
                envelope = min((j-2*d)*(2*e-j) for d,e in combinations(a,2)
                               if 2*d <= j <= 2*e)
                cost = 1+envelope
                assert cost == 1+(j-2*x)*(2*y-j)
                if h <= 6:
                    assert actual_node(x,y,j,7) == cost
                    nodes += 1
                costs.append(cost)
            assert max(costs) == m*m
            tests += 1
    print("PASS",tests,"endpoint patterns,",nodes,"nodes built from explicit samples")


def reachability():
    # A different optimization: dynamic reachability on a fine mesh, no
    # parity choice in the algorithm. Includes nonintegral step limits.
    cases = 0
    for h in range(1,8):
        for mask in range(1<<(h-1)):
            a = [0]+[k for k in range(1,h) if mask >> (k-1)&1]+[h]
            m = max(y-x for x,y in zip(a,a[1:]))
            for top,bot in ((1,1),(1,2),(2,3),(2,1),(5,2),(4,1)):
                scale = 2*bot
                grid = [scale*i for i in a]
                best = [0]
                for t in range(1,grid[-1]+1):
                    i = bisect_right(grid,t-1)
                    x,y = grid[i-1:i+1]
                    v = (t-x)*(y-t)
                    best.append(max(v,min(best[max(0,t-2*top):])))
                assert Q(4*best[-1],scale**2) == max(0,m*m-Q(top,bot)**2)
                cases += 1
    print("PASS",cases,"independent bottleneck optimizations at six step sizes")


def exchange_checks():
    # Build every row and evaluate each intermediate sample separately,
    # including the unmatched slot. Ground labels are invisible to linear().
    moves = paths = 0
    for n in range(1,7):
        k, L = n**3, 2*n**3
        for mask in range(1<<(n-1)):
            a = [0]+[j for j in range(1,n) if mask>>(j-1)&1]+[n]
            m = max(y-x for x,y in zip(a,a[1:]))
            def row(i):
                d = a[i] or L+1
                return [z for r in range(k) for z in
                        ((i*k+r)*(3*L+2), (i*k+r)*(3*L+2)+d)]
            cur = row(0)
            assert linear(cur,L) == (L,0,0)
            for i in range(1,len(a)):
                nxt = row(i)
                for pos in range(L):
                    cur[pos] = nxt[pos]
                    out = sorted(cur)
                    z,x,y = linear(out,L)
                    if n <= 2:
                        assert (z,x,y) == from_counts(out,L)
                    assert z <= 2*L
                    assert 0 <= 4*(y*L-x*x)*n <= (n*m*m+16)*L*L
                    moves += 1
                assert x == L*a[i] and y == L*a[i]**2
            paths += 1
    print("PASS",paths,"exchange paths and",moves,"individual point changes")


def adjacent_checks():
    # Directly compare actual intersections of samples. For p=removed mass,
    # (1-p)*(U-U')^2 <= p*max(cost,cost') on genuine exchange edges.
    edges = 0
    for L in range(2,7):
        space = range(16)
        stats = {}
        for a in combinations(space,L):
            z,x,y = from_pairs(a,L)
            if z <= 2*L:
                stats[a] = (z,x,4*(L*y-x*x))
        for a,(z,x,b) in stats.items():
            for i,old in enumerate(a):
                common = a[:i]+a[i+1:]
                z0 = from_pairs(common,L)[0] - (L-1)
                for new in range(old+1,16):
                    if new in a:
                        continue
                    alt = tuple(sorted(common+(new,)))
                    if alt not in stats:
                        continue
                    z1,x1,b1 = stats[alt]
                    removed = max(z,z1)-L-z0
                    assert 0 <= removed <= L and removed*removed <= 16*L
                    assert (L-removed)*(x-x1)**2 <= removed*max(b,b1)
                    edges += 1
    print("PASS",edges,"admissible edges, including zero common mass")


def hidden_checks():
    # Coordinates of explicit samples for three distinct streams of choices.
    samples = 0
    for N in range(13):
        L = 24*(N+1)
        for j in range(N+1):
            values = set()
            for variant in range(3):
                if j<4:
                    ds = [4]*(j*L//8) + [L+1]*(L//2-j*L//8)
                elif j<7:
                    ds = [j]*(L//2)
                else:
                    ds = []
                    for i in range(L//6):
                        take_first = variant == 0 or (variant==2 and i%2==0)
                        ds.extend([j-3,j+1,j+2] if take_first else [j-2,j-1,j+3])
                c = [t for i,d in enumerate(ds)
                     for t in (i*4*L,i*4*L+d)]
                z,x,y = linear(c,L)
                assert len(c)==L and z<=2*L and x==j*L and 3*y <= (3*j*j+14)*L
                if N==8 and j==7:
                    assert (z,x,y)==(432,1512,11592)
                    assert (z,x,y)==from_counts(c,L)
                values.add((z,x,y))
                samples += 1
            assert len(values)==1
    for s in range(7,123):
        # The six sets of selectors are disjoint across target bits.
        D = set()
        for j in range(7,s+1):
            options = [{j-3,j+1,j+2},{j-2,j-1,j+3}]
            possible = [b for b in range(20,s+4,10) if b in options[0]|options[1]]
            assert len(possible)<=1
            if possible:
                b = possible[0]
                bit = ((b//10+s)%3==0)
                assert (b in options[0]) != (b in options[1])
                D.update(next(o for o in options if (b in o)==bit))
            else:
                D.update(options[0])
        for b in range(20,s-2,10):
            assert (b in D)==((b//10+s)%3==0)
    print("PASS",samples,"hidden-tail samples and 116 finite encoding stages")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    histograms()
    paths()
    reachability()
    exchange_checks()
    adjacent_checks()
    hidden_checks()
