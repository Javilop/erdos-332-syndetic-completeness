"""Finite test for recurring differences in automatic thinnings.

A deterministic partial graph is a sequence of dictionaries digit -> vertex.
Vertex 0 is initial. Supply the set of accepting vertices separately.
Only the standard library is needed. All arithmetic is exact.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, lcm, comb


def charpoly(rows):
    """Faddeev-LeVerrier, coefficients from constant to leading."""
    n = len(rows)
    b = [[int(i == j) for j in range(n)] for i in range(n)]
    result = [1]
    for k in range(1, n + 1):
        b = [[sum(m * b[u][j] for u, m in row.items()) for j in range(n)]
             for row in rows]
        c, rem = divmod(-sum(b[i][i] for i in range(n)), k)
        assert not rem
        result.insert(0, c)
        for i in range(n):
            b[i][i] += c
    return tuple(map(Fraction, result))


def polydiv(p, q):
    r = list(p)
    a = [Fraction()] * max(0, len(r) - len(q) + 1)
    while len(r) >= len(q):
        k = len(r) - len(q)
        a[k] = r[-1] / q[-1]
        for j, v in enumerate(q):
            r[j + k] -= v * a[k]
        while r and not r[-1]:
            r.pop()
    return tuple(a), tuple(r)


def polygcd(p, q):
    while q:
        p, q = q, polydiv(p, q)[1]
    return tuple(t / p[-1] for t in p)


def above(p, x):
    """True if all coefficients of p(X+x) are positive."""
    return all(sum(p[i] * comb(i, j) * x**(i-j)
                   for i in range(j, len(p))) > 0
               for j in range(len(p)))


def critical(polynomials, b):
    # For a monic characteristic polynomial of a nonnegative matrix,
    # above(p,x) iff x > spectral radius. Necessity follows by the
    # positive real Perron root. Sufficiency follows by considering
    # real linear factors and conjugate pairs separately.
    lo, hi = Fraction(0), Fraction(b + 1)
    pool = list(polynomials)
    while len(pool) > 1:
        x = (lo + hi) / 2
        keep = [i for i in pool if not above(polynomials[i], x)]
        if not keep:
            hi = x
            continue
        lo, pool = x, keep
        g = polynomials[pool[0]]
        for i in pool[1:]:
            g = polygcd(g, polynomials[i])
        if len(g) > 1 and all(above(polydiv(polynomials[i], g)[0], lo)
                              for i in pool):
            # All surviving Perron roots are roots of the same gcd.
            # When the radii tie, simplicity puts their Perron root
            # in g and all remaining roots have smaller real part.
            break
    return set(pool)


def reach(start, edges):
    todo = list(start)
    seen = set(todo)
    for u in todo:
        for v in edges[u]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


def components(base, graph, final):
    # After dead states are removed, an initial 0 must be
    # the entire word 0. No empty word is allowed.
    nodes = set(range(len(graph)))
    digits = set(range(base))
    assert base >= 2 and 0 not in final and set(final) <= nodes
    succ = [set(row.values()) for row in graph]
    back = [set() for _ in graph]
    for i, row in enumerate(graph):
        assert set(row) <= digits and succ[i] <= nodes
        for j in succ[i]:
            back[j].add(i)
    trim = reach([0], succ) & reach(final, back)
    z = graph[0].get(0)
    if z in trim:
        assert z in final and not (succ[z] & trim)
    blocks = []
    left = set(trim)
    while left:
        u = min(left)
        C = reach([u], succ) & reach([u], back)
        left -= C
        if len(C) > 1 or u in succ[u]:
            blocks.append(sorted(C))
    if not blocks:
        raise ValueError("the ambient set must be infinite")
    poly = {}
    for i, C in enumerate(blocks):
        index = {x: j for j, x in enumerate(C)}
        poly[i] = charpoly([Counter(index[y] for y in graph[x].values()
                                    if y in index) for x in C])
    which, periods = {}, {}
    for i in sorted(critical(poly, base)):
        C = blocks[i]
        dep = {C[0]: 0}
        todo = [C[0]]
        h = 0
        for u in todo:
            for v in succ[u].intersection(C):
                if v not in dep:
                    dep[v] = dep[u] + 1
                    todo.append(v)
                h = gcd(h, dep[u] + 1 - dep[v])
        assert h >= 1 and len(dep) == len(C)
        periods[i] = h
        which.update((v, i) for v in C)
    return trim, back, which, periods


def tuples(graph, final, trim, back, which, periods):
    modulus = lcm(*periods.values())
    todo = [(v, 0, ()) for v in set(final) & trim]
    seen = set(todo)
    found = set()
    for v, residue, marks in todo:
        variants = [marks]
        if v in which and (not marks or which[marks[0]] != which[v]):
            if residue % periods[which[v]] == 0:
                variants.append((v,) + marks)
        for items in variants:
            if v == 0:
                found.add(items)
            for u in back[v] & trim:
                t = (u, (residue + 1) % modulus, items)
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
    longest = max(map(len, found))
    assert longest > 0
    return sorted(item for item in found if len(item) == longest)


def interior(base, graph, which, marks):
    edges = {u: [(a, v) for a, v in graph[u].items()
                 if which.get(v) == which[u]] for u in which}

    def step(state, x):
        out = set()
        for u, v, c in state:
            for a, r in edges[u]:
                for b, s in edges[v]:
                    z = c * base + a - b - x
                    # For a non-endpoint x, tails lie in (0,1).
                    # The bounded discrepancy must then be 0 or 1.
                    # Closedness extends the coverage test to endpoints.
                    if 0 <= z <= 1:
                        out.add((r, s, z))
        return frozenset(out)

    # Reachability of the empty subset can only be lost along a zero
    # edge, never regained. It suffices to inspect the eventual cycle.
    start = frozenset((v, v, 0) for v in marks)
    seen = set()
    while start not in seen:
        seen.add(start)
        start = step(start, 0)
    todo, seen = [start], {start}
    for state in todo:
        if not state:
            return False
        for x in range(base):
            v = step(state, x)
            if not any(w <= v for w in seen):
                # If an earlier subset survives all extensions, a
                # superset does too. Each step is monotone, so induction
                # over the remaining length proves the pruning rule.
                seen.add(v)
                todo.append(v)
    return True


def classify(base, graph, final):
    trim, back, which, periods = components(base, graph, final)
    marks = tuples(graph, final, trim, back, which, periods)
    good = {qs: interior(base, graph, which, qs) for qs in marks}
    return all(good.values()), good


def ternary_examples():
    for b in range(2, 20):
        for k in range(2, b + 1):
            # Canonical positive words, digits 0,...,k-1.
            g = [{x: 1 for x in range(1, k)}, {x: 1 for x in range(k)}]
            assert classify(b, g, {1})[0] == (2*k-1 >= b)
    assert classify(3, [{1: 1}, {0: 1}], {1})[0] is False
    # Inaccessible and non-coaccessible components do not count.
    g = [{1: 1, 2: 2}, {0: 1}, {i: 2 for i in range(3)},
         {i: 3 for i in range(3)}]
    assert classify(3, g, {1, 3}) == (False, {(1,): False})


def pair_example():
    U, V = {0, 2, 4, 11, 14}, {0, 2, 6, 9, 14}
    graph = [{1: 1}, {x: 1 for x in U}, {x: 2 for x in V}]
    graph[1][1] = 2
    assert classify(15, graph, {2}) == (True, {(1, 2): True})
    for W in (U, V):
        assert classify(15, [{1: 1}, {x: 1 for x in W}], {1})[0] is False
    full = {0, 1}

    def step(A, C, x):
        return {r for a in A for b in A for z in C
                if (r := 15*z + a - b - x) in full}

    for x in range(15):
        for A in (U, V):
            assert step(A, full, x) == full
        for s in full:
            P, Q = (step(A, {s}, x) for A in (U, V))
            if x in (0, 1, 13, 14, 12 - 10*s):
                assert P == Q == {s ^ int(x in (1, 13))}
            else:
                assert full in (P, Q)
    assert not step(U, {0}, 5) and not step(V, {0}, 10)


def phase_graph(longer):
    base = [{0: 1, 1: 3}, {0: 2, 2: 2}, {0: 1, 2: 1, 3: 5},
            {0: 4, 1: 4}, {0: 3, 1: 3, 3: 5}, {0: 0}]
    result = [{1: 1}]
    for off in (1, 7):
        result.extend({d: v+off for d, v in row.items()} for row in base)
    if longer:
        result[1][2] = 13
        result.append({0: 7})
    else:
        result[1][2] = 7
    return result


def run():
    if not __debug__:
        raise RuntimeError("run without -O so that checks stay enabled")
    ternary_examples()
    pair_example()
    for longer in (True, False):
        verdict, detail = classify(4, phase_graph(longer), {7})
        assert verdict == (not longer)
        assert len(detail) == 9
        assert all(v == verdict for v in detail.values())
        print("base 4, connector", "20" if longer else "2", len(detail), verdict)
    print("All checks passed.")


if __name__ == "__main__":
    run()
