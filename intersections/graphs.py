"""Small exact checks for extremal graphs and their simultaneous distance encoding."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd


def demand(condition):
    if not condition:
        raise ValueError("unexpected finite graph identity")


def circular(a, b):
    return {(i, j) for i, j in combinations(range(b), 2) if a <= j - i <= b - a}


def independents(m, edges):
    forb = [(1 << i) | (1 << j) for i, j in edges]
    return [s for s in range(1 << m) if all((e & s) != e for e in forb)]


def hall(m, ind):
    # Every independent set of any induced subgraph is inherited from G.
    return min(Fraction(max((s & y).bit_count() for s in ind), y.bit_count())
               for y in range(1, 1 << m))


def primal_dual(m, edges, vertex, distribution):
    ind = independents(m, edges)
    v = sum(vertex)
    total = sum(p for _, p in distribution)
    demand(min(vertex) > 0 and min(p for _, p in distribution) > 0)
    demand(all(s in ind for s, _ in distribution))
    lower = min(Fraction(sum(p for s, p in distribution if s >> i & 1), total)
                for i in range(m))
    upper = max(Fraction(sum(vertex[i] for i in range(m) if s >> i & 1), v)
                for s in ind)
    demand(upper == lower)
    return upper


def examples():
    # Wheel on a pentagon, with centre 5 and rim 0,...,4.
    edges = circular(2, 5) | {(i, 5) for i in range(5)}
    ind = independents(6, edges)
    demand(hall(6, ind) == Fraction(1, 3))
    distribution = [(1 << 5, 2)] + [((1 << i) | (1 << ((i + 1) % 5)), 1) for i in range(5)]
    demand(primal_dual(6, edges, [1] * 5 + [2], distribution) == Fraction(2, 7))
    print("PASS wheel: lists 1/3, disjoint uniform tests 2/7")
    graphs = [(6, edges)]
    for b in range(2, 13):
        for a in range(1, b // 2 + 1):
            if gcd(a, b) != 1:
                continue
            edges = circular(a, b)
            dist = [(sum(1 << ((i + d) % b) for d in range(a)), 1) for i in range(b)]
            demand(primal_dual(b, edges, [1] * b, dist) == Fraction(a, b))
            demand(hall(b, independents(b, edges)) == Fraction(a, b))
            graphs.append((b, edges))
    print("PASS", len(graphs) - 1, "circular graphs for all reduced a/b <= 1/2, b <= 12")
    return graphs


def code(graphs):
    # Reserve a separate range of 2-adic valuations for each finite graph.
    allowed = []
    tests = []
    lo = 0
    for m, edges in graphs:
        lab = [1 << (lo + i) for i in range(m)]
        mod = 1 << (lo + m + 2)
        for i, j in edges:
            allowed.append((mod, lab[j] - lab[i]))
        for i, j in combinations(range(m), 2):
            for d, flip in product([0, 1, 2, 9], [-1, 1]):
                tests.append((abs(d * mod + flip * (lab[j] - lab[i])), (i, j) in edges))
        lo += m + 2
    for x, expected in tests:
        demand(any((x - r) % m == 0 or (x + r) % m == 0 for m, r in allowed) == expected)
    print("PASS", len(tests), "lifted pairs against",len(allowed),"signed residue classes")


if __name__ == "__main__":
    code(examples())
