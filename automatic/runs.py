"""Bounds for selections with bounded runs of deletions, using automatic332.py.

Run from the automatic directory with python3 -B runs.py FILE.json K,
or without arguments for the finite checks. No external dependencies.
"""
import json
import sys
from math import comb
from pathlib import Path

from automatic332 import DFA, recurring, optimal_gap


class Profile:
    """The value at n is max k such that the rich indices have syndetic D."""

    def __init__(self, source):
        self.rows = source.rows
        self.base = source.base
        self.initial = tuple(int(i in source.final) for i in range(len(self.rows)))
        self.cache = {}

    def width(self, states):
        if states not in self.cache:
            machine = DFA(self.rows, states)
            self.cache[states] = optimal_gap(recurring(machine))
        return self.cache[states]

    def at(self, counts, k):
        return self.width(frozenset(i for i, t in enumerate(counts) if t >= k))

    def levels(self):
        counts = self.initial
        while True:
            yield counts
            counts = tuple(sum(counts[j] for j in row) for row in self.rows)

    def capacity(self, counts):
        for k in sorted(set(counts), reverse=True):
            if k and self.at(counts, k) is not None:
                return k
        return 0

    def bound(self, k):
        if type(k) is not int or k < 1:
            raise ValueError("K must be a positive integer")
        if self.at(self.initial, 1) is None:
            return dict(k=k, base=self.base, bound=None)
        for n, counts in enumerate(self.levels()):
            c = self.at(counts, k)
            if c is not None:
                m = self.base**n
                return dict(k=k, base=self.base, scale=n, cell=m,
                            capacity=self.capacity(counts), index_width=c,
                            bound=(c + 2)*m - 2)


def exceptional(a):
    rows = tuple((j, j, j+1) for j in range(a+1)) + ((a+1,)*3,)
    return DFA(rows, frozenset(range(a+1)))


def complementary(u, v):
    # States: initial, common, X only, Y only, dead.
    b = u*v
    def step(state, i):
        if state == 0:
            return {0: 0, 1: 1}.get(i, 4)
        x = i < u and state in (1, 2)
        y = i % u == 0 and state in (1, 3)
        return 1 if x and y else 2 if x else 3 if y else 4

    rows = tuple(tuple(step(t, i) for i in range(b)) for t in range(5))
    return DFA(rows, frozenset({1, 2, 3}))


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def checks():
    # Compute exceptional-digit and complementary capacities by the
    # recurrence algorithm, then compare with the closed formulae.
    cases = 0
    for a in range(4):
        machine = Profile(exceptional(a))
        for n, counts in zip(range(33), machine.levels()):
            value = sum(comb(n, j)*2**(n-j) for j in range(min(n, a)+1))
            check(machine.capacity(counts) == value, a, n)
            check(machine.at(counts, value) == 1, a, n)
            cases += 1
    check(Profile(exceptional(1)).bound(100) ==
          dict(k=100, base=3, scale=5, cell=243, capacity=112,
               index_width=1, bound=727))
    for u, v in [(2, 2), (2, 3), (2, 7), (3, 5), (4, 4)]:
        source = complementary(u, v)
        machine = Profile(source)
        for n, counts in zip(range(33), machine.levels()):
            check(machine.capacity(counts) == u**n, u, v, n)
            check(machine.at(counts, u**n) == 1, u, v, n)
            cases += 1
        check(Profile(DFA(source.rows, frozenset({1, 3}))).bound(2)["bound"]
              is None, u, v)
    print("PASS", cases, "capacity levels and five unsuccessful single branches")

    # Check every rounding phase, including negative start points. The
    # opposite offsets for distances C and 2C test sharpness of the width.
    trials = 0
    for c in range(1, 13):
        for m in range(1, 29):
            gap = (c+2)*m-2
            check(2*c*m+(m-1) - (c*m-(m-1)) == gap, c, m)
            for z in range(-m, m):
                w = (z+2*m-2)//m
                for d in range(w, w+c):
                    for shift in range(1-m, m):
                        check(z <= d*m+shift < z+gap, c, m, z, d, shift)
                        trials += 1
    print("PASS", trials, "integer window tests")


def main():
    if len(sys.argv) == 1:
        checks()
        return
    if len(sys.argv) != 3:
        raise SystemExit("usage: python3 -B runs.py FILE.json K")
    entries = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    results = []
    for item in entries:
        source = DFA(tuple(map(tuple, item["rows"])), frozenset(item["final"]))
        results.append(Profile(source).bound(int(sys.argv[2])))
    print(json.dumps(results, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
