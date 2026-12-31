"""Cross-check the controller algorithm and the finite patch calculations."""
from itertools import combinations, product
from random import Random
from controllers import classify


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def brute(edges, k=2, start=0):
    """Enumerate all possible recurrent supports, then all finite prefixes modulo masks."""
    vertices = {start} | {v for e in edges for v in e[:2]}
    outputs = []
    for r in range(1, len(edges)+1):
        for support in combinations(edges, r):
            v = {x for e in support for x in e[:2]}
            pairs = {(x, x) for x in v} | {e[:2] for e in support}
            for h in v:
                pairs |= {(a, b) for a in v for b in v if (a,h) in pairs and (h,b) in pairs}
            if len(pairs) != len(v)**2:
                continue
            emits, resets = set(), set()
            for _, _, i, mask in support:
                if i != -1:
                    emits.add(i)
                resets.update(j for j in range(k) if mask & (1 << j))
            outputs.append((v, emits-resets))
    tops = {(start, frozenset())}
    while True:
        before = len(tops)
        tops |= {(b, mask | frozenset(j for j in range(k) if c & (1 << j)))
                 for a, b, _, c in edges for u, mask in tops if a == u}
        if len(tops) == before:
            break
    if any(not clean and any(u in v for u, _ in tops) for v, clean in outputs):
        return False, None
    # From a given position check all loop-entry possibilities by a
    # bounded backward fixed point on the tracks still requiring a reset.
    bad = {(u, frozenset(clean)) for v, clean in outputs for u in v}
    while True:
        before = len(bad)
        bad |= {(a, frozenset(j for j in need if not (c & (1 << j))))
                for a, b, _, c in edges for t, need in bad if b == t}
        if len(bad) == before:
            break
    # A reset-free recurrent track has to have reset on the prefix
    # after the cutoff for the proposed uniform bound to fail.
    ends = {u for u, need in bad if not need}
    # Compute lengths of paths to a bad end in reverse.
    largest = -1
    for s in range(len(vertices)+1):
        if start in ends:
            largest = s
        ends = {u for u,v,_,_ in edges if v in ends}
    if largest == len(vertices):
        return True, None
    return True, 3**(largest+1)


def graphs():
    total = 0
    universe = list(product(range(2), range(2), (-1,0,1), range(4)))
    for r in range(4):
        for edges in combinations(universe, r):
            outcome = classify(edges)
            reference = brute(edges)
            check(outcome == reference, edges, outcome, reference)
            total += 1
    rng = Random(332)
    pool = list(product(range(4), range(4), (-1,0,1,2), range(8)))
    for _ in range(300):
        edges = rng.sample(pool, rng.randint(4,8))
        check(classify(edges) == brute(edges,3), edges)
    print("Graph comparisons", total, "exhaustive and 300 seeded larger examples")
    check(classify([(0,0,0,2)]) == (True,1))
    check(classify([(0,0,1,1)]) == (True,1))
    check(classify([(0,0,0,2),(0,0,1,1)]) == (False,None))
    check(classify([(0,0,0,0),(0,1,-1,1),(1,1,0,0)]) == (True,None))
    check(classify([(0,1,-1,0),(1,2,0,1),(2,2,0,0)]) == (True,9))
    check(classify([(0,0,-1,0)]) == (False,None))
    check(classify([(0,0,0,0),(2,2,1,2)]) == (True,1))


def fan(p, d):
    points = {0}
    for t in range(p, d):
        points |= {x + 3**t for x in points}
    return points


def patches(A, n):
    span, distance = 3**(n+1), 3**n
    words = {}
    for a in A:
        j, u = divmod(a, span)
        if j > 0:
            words.setdefault(j, set()).add(u)
    out = set()
    for j,w in words.items():
        w = set(w)
        end = max(w) + distance
        w.update(span+u for u in words.get(j+1, ()) if span+u <= end)
        if len(w) >= 2:
            out.add(tuple(sorted(w)))
    return out


def finite():
    for mask in range(1 << 14):
        A = {i for i in range(14) if mask & (1 << i)}
        for n in (0,1):
            d = 3**n
            direct = {b-a for a in A for b in A if 3*d <= a < b <= a+d}
            observed = {b-a for W in patches(A,n) for a in W for b in W if a < b <= a+d}
            check(direct == observed, A,n)
    check(patches({5,6},0) == {(2,3)})
    print("Patch comparisons", 2*(1 << 14), "including the boundary pair 5,6")
    for d in range(9):
        for p in range(d+1):
            block = fan(p,d)
            radius = (3**d-3**p)//2
            check({b-a for a in block for b in block} == set(range(-radius,radius+1,3**p)))
    rng = Random(719332)
    for _ in range(250):
        k = rng.randint(1,4)
        A = set()
        floors = [0]*k
        for d in range(10):
            i = rng.randrange(k)
            if rng.randrange(3):
                A.update(3**d+x for x in fan(floors[i],d))
            for j in range(k):
                if not rng.randrange(5):
                    floors[j] = d+1
        check(all(len(patches(A,n)) <= k for n in range(10)))
    print("45 balanced ternary tables and 2500 finite width tests")


if __name__ == "__main__":
    graphs()
    finite()
