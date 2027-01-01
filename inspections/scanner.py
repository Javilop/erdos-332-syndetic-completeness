"""Independent finite implementation of the two statistics in INSPECTIONS.

Supply the complete list of occupied sites below the requested horizon, e.g.
  echo '{"radius":20,"sites":[0,1,2,3]}' | python3 -IBS scanner.py
Missing sites inside the prefix count as unoccupied. Sites above it are ignored.
A pass refers ONLY to this radius. No claim is made about the infinite input.
"""
from bisect import bisect_right
from itertools import combinations
from math import isqrt
from random import Random
import json
import sys


def allowance(j):
    h = 4*j*j
    return h*(h+1)


def horizon(r):
    return (4*r*r+2)**3


def strip(sites, n, t, m):
    """Return left sites of an admissible strip, or None if none exists.
    sites is a strictly increasing list, 0 <= sites[i] < n.
    """
    if t < 0 or m < 1:
        raise ValueError("invalid length or tolerance")
    if t > len(sites) or t*(t+5)//2 > n:
        return None
    # h -> (last endpoint, linked predecessor chain). A complete pair
    # may be left unmarked. Smaller endpoints dominate at fixed h.
    state = {0: (t-1, None)}
    for d in range(1, t+1):
        next_state = {}
        # Marking this pair requires only the earliest state, over all h.
        last, path = min(state.values(), key=lambda item: item[0])
        for z in range(bisect_right(sites, last), len(sites)):
            x = sites[z]
            if x+d >= n:
                break
            j = bisect_right(sites, x+d)
            if sites[j-1] == x+d:
                next_state[0] = (x+d, (x, path))
                break
        for h, (last, path) in state.items():
            if h+1 >= m:
                continue
            j = bisect_right(sites, last)
            if j < len(sites) and sites[j]+d < n:
                x = sites[j]
                next_state[h+1] = (x+d, (x, path))
        if not next_state:
            return None
        state = next_state
    _, path = min(state.values(), key=lambda item: item[0])
    result = []
    while path is not None:
        x, path = path
        result.append(x)
    return result[::-1]


def first(r, test):
    """First true in a monotone boolean list indexed from 1, default r+1."""
    lo, hi = 1, r+1
    while lo < hi:
        mid = (lo+hi)//2
        if test(mid):
            hi = mid
        else:
            lo = mid+1
    return lo


def scan(radius, sites):
    if type(radius) is not int or radius < 0:
        raise ValueError("expected a nonnegative integer radius")
    n = horizon(radius)
    if type(sites) is not list or any(type(x) is not int or x < 0 for x in sites):
        raise ValueError("expected a list of nonnegative integers")
    a = sorted({x for x in sites if x < n})
    j = first(radius, lambda t: strip(a, n, t, 1) is None)
    delta = first(radius, lambda m: strip(a, n, radius, m) is not None)
    return dict(radius=radius, horizon=n, obstruction=j, tolerance=delta,
                allowance=allowance(j), passes_at_this_radius=delta <= allowance(j),
                full_left=strip(a, n, j-1, 1),
                tolerant_left=strip(a, n, radius, delta) if delta <= radius else None)


def valid(a, n, t, m, row):
    """Literal definition, without dynamic programming or marked pairs."""
    if row is None or len(row) != t:
        return False
    if not all(t <= x and x in a and x+i+1 < n and
               all(x+i+1 < y for y in row[i+1:]) for i, x in enumerate(row)):
        return False
    return all(any(row[i]+i+1 in a for i in range(s, s+m))
               for s in range(t-m+1))


def oracle(a, n, t, m):
    return any(valid(a, n, t, m, row)
               for row in combinations([x for x in a if x >= t], t))


def trace(r, ones):
    a = []
    j = 0

    def gap(z):
        u = isqrt(z)
        return min(u, z-u*u)+1

    for i in range(4*r*r):
        left = (i+2)**3
        d = gap(j) if i in ones else (j+2)*gap(i)
        a.extend([left, left+d])
        j += i in ones
    return a


def tests():
    if not __debug__:
        raise ValueError("tests require assertions")
    cases = 0
    # Exhaust all binary words up to length 12. Check every slot/window
    # directly, including m>t, empty words and endpoints at the ceiling.
    for n in range(13):
        for mask in range(1 << n):
            a = [z for z in range(n) if mask >> z & 1]
            for t in range(5):
                for m in range(1, t+2):
                    row = strip(a, n, t, m)
                    assert (row is not None) == oracle(a, n, t, m), (a, n, t, m)
                    assert row is None or valid(a, n, t, m, row)
                    cases += 1
    print("PASS", cases, "exhaustive strip comparisons on all 8191 words")
    rng = Random(332)
    for _ in range(900):
        n = rng.randrange(9, 110)
        a = sorted(rng.sample(range(n), rng.randrange(min(14, n)+1)))
        t = rng.randrange(1, 8)
        m = rng.randrange(1, t+2)
        row = strip(a, n, t, m)
        assert (row is not None) == oracle(a, n, t, m)
        assert row is None or valid(a, n, t, m, row)
    print("PASS 900 longer strip comparisons")
    for r in range(13):
        for _ in range(40):
            a = sorted(rng.sample(range(130), rng.randrange(131)))
            d = scan(r, a[::-1]+a+[horizon(r), horizon(r)+1])
            j = min((i for i in range(1, r+1) if strip(a, horizon(r), i, 1) is None),
                    default=r+1)
            m = min((i for i in range(1, r+1) if strip(a, horizon(r), r, i) is not None),
                    default=r+1)
            assert (d["obstruction"], d["tolerance"]) == (j, m)
    print("PASS 520 binary search, order, duplicate and truncation checks")
    for j in (1, 2):
        m = allowance(j)
        for r in (m, m+1, 2*m+1):
            # A finite subset of the extremal example, retaining all pairs
            # needed by the displayed construction.
            a = set(range((j-1)*(j+4)//2))
            for i in range(1, r+1):
                x = m*(r+1)*i
                a.add(x)
                if i % m == 0:
                    a.add(x+i)
            d = scan(r, sorted(a))
            assert (d["obstruction"], d["tolerance"]) == (j, m)
            assert valid(a, horizon(r), r, m, d["tolerant_left"])
        assert not scan(m, [m*(m+1)*i for i in range(1, m+1)]+
                        list(range((j-1)*(j+4)//2)))["passes_at_this_radius"]
    print("PASS 6 instances attaining equality and 2 failing neighbours")
    for r in (20, 23, 40):
        for b in (set(), {0}, {r*r+5}, {r*r, r*r+2*r+1, 4*r*r-1},
                  set(range(4*r*r)), set(range(1, 4*r*r, 11))):
            a = trace(r, b)
            d = scan(r, a)
            assert d["passes_at_this_radius"]
            assert valid(set(a), horizon(r), r, d["tolerance"], d["tolerant_left"])
    print("PASS 18 complete switch prefixes")


if __name__ == "__main__":
    if sys.argv[1:] == ["--test"]:
        tests()
    elif sys.argv[1:]:
        raise SystemExit(__doc__)
    else:
        task = json.load(sys.stdin)
        print(json.dumps(scan(task["radius"], task["sites"]), indent=2))
