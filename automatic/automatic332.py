"""Finite test for adjoining arbitrary positive-density inputs to automatic sets.

Usage: python3 automatic332.py FILE.json
Input is a nonempty JSON list of deterministic digit automata in one base.
Each object has 'rows' (transition table) and 'final' (accepting state numbers).
State 0 is initial. Read most significant digits first, also allowing leading zeros.
Only the standard library is needed. The subset construction can be exponential.
"""
from collections import deque
from dataclasses import dataclass
from functools import lru_cache
import json
from math import gcd
import sys


@dataclass(frozen=True)
class DFA:
    rows: tuple
    final: frozenset

    def __post_init__(self):
        if not self.rows or self.base < 2 or self.rows[0][0] != 0:
            raise ValueError('Expected a nonempty DFA with a leading-zero self-loop')
        for r in self.rows:
            if len(r) != self.base or any(type(j) != int or j < 0 or j >= len(self.rows) for j in r):
                raise ValueError('Bad transition table')
        if any(type(j) != int or j < 0 or j >= len(self.rows) for j in self.final):
            raise ValueError('Bad accepting states')

    @property
    def base(self):
        return len(self.rows[0])

    def accepts(self, n):
        if n < 0:
            raise ValueError('Use nonnegative integers')
        t, digits = 0, []
        while n:
            n, r = divmod(n, self.base)
            digits.append(r)
        for x in reversed(digits):
            t = self.rows[t][x]
        return t in self.final

    def data(self):
        return dict(rows=self.rows, final=sorted(self.final))


def explore(base, start, step, done):
    states, number, rows, final = [start], {start: 0}, [], set()
    for i, s in enumerate(states):
        if done(s):
            final.add(i)
        row = []
        for digit in range(base):
            v = step(s, digit)
            if v not in number:
                number[v] = len(states)
                states.append(v)
            row.append(number[v])
        rows.append(tuple(row))
    return DFA(tuple(rows), frozenset(final))


def minimal(D):
    D = explore(D.base, 0, lambda i, e: D.rows[i][e], D.final.__contains__)
    color = [int(i in D.final) for i in range(len(D.rows))]
    while True:
        ids, refined = {}, []
        for i, row in enumerate(D.rows):
            key = (color[i], tuple(color[j] for j in row))
            refined.append(ids.setdefault(key, len(ids)))
        if len(set(color)) == len(ids):
            break
        color = refined
    rows = [None] * len(ids)
    for i, row in enumerate(D.rows):
        rows[refined[i]] = tuple(refined[j] for j in row)
    return DFA(tuple(rows), frozenset(refined[i] for i in D.final))


def common(automata):
    if not automata or len({A.base for A in automata}) != 1:
        raise ValueError('Use one or more DFAs in one base')
    return minimal(explore(automata[0].base, (0,) * len(automata),
        lambda s, e: tuple(A.rows[i][e] for i, A in zip(s, automata)),
        lambda s: all(i in A.final for i, A in zip(s, automata))))


def recurring(A):
    """Recognize the positive differences with infinitely many witnesses."""
    b = A.base

    @lru_cache(None)
    def step(state, e, first=False):
        i, j, c = state
        out = set()
        for x in range(b):
            for nxt in (0, 1):
                y = x + e + nxt - b*c
                if 0 <= y < b and (not first or y != 0):
                    out.add((A.rows[i][x], A.rows[j][y], nxt))
        return frozenset(out)

    # Reachable after a positive-length prefix of zero digits of the difference,
    # with the first digit of the larger summand nonzero.
    reach = set(step((0, 0, 0), 0, True))
    todo = list(reach)
    for v in todo:
        for w in step(v, 0):
            if w not in reach:
                reach.add(w)
                todo.append(w)

    # Keep exactly the cycle descendants in that zero graph.
    indeg = {v: 0 for v in reach}
    for v in reach:
        for w in step(v, 0):
            indeg[w] += 1
    prune = deque(v for v in reach if not indeg[v])
    while prune:
        v = prune.popleft()
        reach.remove(v)
        for w in step(v, 0):
            indeg[w] -= 1
            if not indeg[w]:
                prune.append(w)
    start = frozenset(reach)
    return minimal(explore(b, (False, start),
        lambda t, e: (t[0] or e != 0, frozenset(w for v in t[1] for w in step(v, e))),
        lambda t: t[0] and any(c == 0 and i in A.final and j in A.final for i, j, c in t[1])))


def product_graph(D, d, z):
    """Accept t when d divides t and b^z t is in the positive spectrum D."""
    if d < 1 or z < 0:
        raise ValueError('Bad modulus or zero count')
    marked = set(D.final)
    for _ in range(z):
        marked = {i for i, row in enumerate(D.rows) if row[0] in marked}
    return explore(D.base, (0, 0),
        lambda t, e: (D.rows[t[0]][e], (D.base*t[1]+e) % d),
        lambda t: t[1] == 0 and t[0] in marked)


def components(rows):
    # Iterative Kosaraju with an explicit postorder.
    n = len(rows)
    rev = [[] for _ in range(n)]
    for i, row in enumerate(rows):
        for j in row:
            rev[j].append(i)
    order, seen = [], set()
    for i in range(n):
        if i in seen:
            continue
        stack = [(i, False)]
        while stack:
            x, done = stack.pop()
            if done:
                order.append(x)
            elif x not in seen:
                seen.add(x)
                stack.append((x, True))
                stack.extend((v, False) for v in rows[x])
    seen.clear()
    for i in reversed(order):
        if i in seen:
            continue
        comp = {i}
        seen.add(i)
        todo = [i]
        for x in todo:
            for v in rev[x]:
                if v not in seen:
                    seen.add(v)
                    comp.add(v)
                    todo.append(v)
        yield comp


def obstruction(D):
    """Return one unmarked terminal cyclic class, or None."""
    for comp in components(D.rows):
        if any(y not in comp for x in comp for y in D.rows[x]):
            continue
        start = min(comp)
        todo, depths, period = [start], {start: 0}, 0
        for x in todo:
            for y in D.rows[x]:
                if y not in depths:
                    depths[y] = depths[x]+1
                    todo.append(y)
                period = gcd(period, depths[x]+1-depths[y])
        if period == 0:
            raise ArithmeticError('terminal component without a cycle')
        present = {depths[x] % period for x in comp & D.final}
        for r in range(period):
            if r not in present:
                return dict(root=start, period=period, unmarked_class=r)
    return None


def optimal_gap(D):
    """Least gap of {0} union the positive language and its reflection.
    None signifies an unbounded gap. Count missing runs in all aligned blocks
    of a common length and then across every possible adjacent pair.
    """
    if obstruction(D) is not None:
        return None
    b = D.base
    T = explore(b, (False, 0), lambda s, e: (s[0] or e != 0, D.rows[s[1]][e]),
                lambda s: not s[0] or s[1] in D.final)
    # A tuple records length, leading, trailing and maximum run of zeros.
    def merge(a, c):
        L, x, y, z = a
        M, u, v, w = c
        return (L+M, x if x < L else L+u, v if v < M else M+y, max(z, w, y+u))
    counts = [(1, 0, 0, 0) if i in T.final else (1, 1, 1, 1) for i in range(len(T.rows))]
    while any(k == f for k, f, _, _ in counts):
        new = []
        for row in T.rows:
            cur = (0, 0, 0, 0)
            for i in row:
                cur = merge(cur, counts[i])
            new.append(cur)
        counts = new
    # Carry at the transition t -> t+1. Initially the last differing
    # non-carry digit increases by one. Trailing maximal digits become zero.
    adj = {(row[d], row[d+1]) for row in T.rows for d in range(b-1)}
    todo = list(adj)
    for i, j in todo:
        edge = (T.rows[i][-1], T.rows[j][0])
        if edge not in adj:
            adj.add(edge)
            todo.append(edge)
    return 1 + max(merge(counts[i], counts[j])[3] for i, j in adj)


def decision(D):
    D = minimal(D)
    n = len(D.rows)
    ans = dict(base=D.base, spectrum_states=n,
               ordinary_syndetic=obstruction(D) is None, ordinary_gap=optimal_gap(D))
    tests = []
    for d in range(1, n+1):
        if gcd(d, D.base) != 1:
            continue
        P = product_graph(D, d, n-1)
        tests.append([d, len(P.rows)])
        bad = obstruction(P)
        if bad is not None:
            return dict(ans, universal=False, tests=tests,
                        failure=dict(d=d, zero_digits=n-1, **bad))
    return dict(ans, universal=True, tests=tests)


def solve(automata):
    return decision(common([recurring(A) for A in automata]))


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    with open(sys.argv[1], encoding='utf-8') as file:
        data = json.load(file)
    automata = [DFA(tuple(map(tuple, obj['rows'])), frozenset(obj['final'])) for obj in data]
    print(json.dumps(solve(automata), indent=2))
