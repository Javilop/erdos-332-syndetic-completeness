"""Independent cross-check. From this directory use python3 -BI cross_check.py."""
from itertools import product
from math import lcm
from pathlib import Path
from runpy import run_path
from hashlib import sha256

script = Path('thinning.py')
if sha256(script.read_bytes()).hexdigest() != 'd60766bfd9b94fc1e38b6e6affddec5bfe7bf815a6050fb95922e0c72eeabaae':
    raise ValueError('Inspect the new version first')
api = run_path(str(script))
classify, interior = api['classify'], api['interior']


def check(test):
    if not test:
        raise ArithmeticError('comparison failed')


def exhaustive(b, graph, marks):
    # Simulate the full discrepancy test, with no inclusion pruning.
    def step(Q, x):
        return frozenset((r, s, c) for u, v, t in Q
                         for a, r in graph[u].items() for a1, s in graph[v].items()
                         if abs(c := b*t+a-a1-x) <= 2)

    Q = frozenset((q, q, 0) for q in marks)
    past = set()
    while Q not in past:
        past.add(Q)
        seen = {Q}
        queue = [Q]
        for C in queue:
            if not C:
                break
            for x in range(b):
                D = step(C, x)
                if D not in seen:
                    queue.append(D)
                    seen.add(D)
        else:
            return True
        Q = step(Q, 0)
    return False


def compare():
    tests = 0
    for b in (2, 3):
        for row in product((-1, 0, 1), repeat=b*2):
            graph = [{i: row[j*b+i] for i in range(b) if row[j*b+i] != -1} for j in (0, 1)]
            if 1 not in graph[0].values() or 0 not in graph[1].values():
                continue
            for marks in ((0,), (1,), (0, 1)):
                check(exhaustive(b, graph, marks) == interior(b, graph, {0: 0, 1: 0}, marks))
                tests += 1
    print('full discrepancy vs pruned saturation', tests)


def chain(base, t, hs, lengths):
    # Chain of three critical cyclic components with common row sum.
    graph, heads = [{1: 1}], []
    for h in hs:
        r = len(graph)
        heads.append(r)
        for i in range(h):
            graph.append({a: r+(i+1) % h for a in range(t)})
    for q, u, ell in zip(heads, heads[1:], lengths):
        if ell > 1:
            graph[q][base-1] = len(graph)
            for _ in range(ell-2):
                graph.append({0: len(graph)+1})
            graph.append({0: u})
        else:
            graph[q][base-1] = u
    ans, marks = classify(base, graph, {heads[-1]})
    check(ans == (2*t-1 >= base))
    H = lcm(*hs)
    expected = set()
    for j in range(H//hs[1]):
        for k in range(H//hs[2]):
            a = lengths[1]+k*hs[2]
            c = lengths[0]+j*hs[1]+a
            expected.add((heads[0]+c % hs[0], heads[1]+a % hs[1], heads[2]))
    check(set(marks) == expected)


def algebraic():
    # A two-cycle with counts 1,2 and a four-cycle with counts 1,1,2,2
    # have equal Perron roots sqrt(2). A simple cycle is subcritical.
    g = [{1: 1}, {0: 2, 2: 3}, {0: 1, 1: 1}, {0: 3, 1: 4},
         {0: 5}, {0: 6}, {0: 7, 1: 7}, {0: 4, 1: 4}]
    ok, detail = classify(3, g, {4})
    check(not ok and set(detail) == {(1, 4), (2, 4)})
    print('equal algebraic roots with distinct polynomials', detail)


if __name__ == '__main__':
    compare()
    tests = 0
    for b, t in ((2, 1), (3, 2), (4, 2)):
        for hs in ((1, 1, 1), (2, 3, 4), (4, 3, 2), (2, 4, 2), (3, 3, 4), (4, 4, 4)):
            for lengths in product((1, 2, 3), repeat=2):
                chain(b, t, hs, lengths)
                tests += 1
    print('phase sets from explicit chain lengths', tests)
    algebraic()
