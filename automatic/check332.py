"""Finite regression tests. Run from this directory using python3 -B check332.py."""
from itertools import product
from math import gcd
from automatic332 import DFA, explore, minimal, common, recurring, decision, solve, obstruction, product_graph
import json


def ok(test, *msg):
    if not test:
        raise ArithmeticError(msg)


def positive():
    # In base 4, a marker digit 1 followed either by digits 0,1 with
    # an even number of ones, or by digits 0,2.
    return DFA(((0, 1, 5, 5), (1, 2, 4, 5), (2, 3, 5, 5),
                (3, 2, 5, 5), (4, 5, 4, 5), (5, 5, 5, 5)), frozenset({1, 3, 4}))


def modular(m):
    # Quotient by m has marker 1 and then a suffix in {0,1}* if
    # remainder nonzero and in {0,2}* otherwise.
    rows = ((0, 1, 4, 4), (1, 2, 3, 4), (2, 2, 4, 4), (3, 4, 3, 4), (4, 4, 4, 4))

    def step(state, e):
        i, r = state
        digit, rem = divmod(4*r+e, m)
        return rows[i][digit], rem
    return minimal(explore(4, (0, 0), step,
                   lambda t: t[0] in ((1, 2) if t[1] else (1, 3))))


def C(k):
    vals = [(0, 0)]
    for _ in range(k):
        vals = [(4*x+d, t ^ d) for x, t in vals for d in (0, 1)]
    return vals


def samples():
    A = positive()
    p = recurring(A)
    v = C(8)
    block = {x for x, t in v if not t} | {2*x for x, _ in v}
    ok({n-4**8 for n in range(4**8, 2*4**8) if A.accepts(n)} == block)
    ds = {x-y for x in block for y in block if x > y}
    ok(all(p.accepts(n) == (n in ds) for n in range(4096)))
    ok(decision(p)['universal'] and decision(p)['ordinary_gap'] == 2)
    for i in range(10):
        for j in range(i):
            ok(not p.accepts(7*(4**(3*i)-4**(3*j))))
    ok(solve([A, A])['universal'])
    print('parity example', decision(p))
    vals = {x for x, _ in v}
    dd = {x-y for x in vals for y in vals}
    for m in range(2, 13):
        B = modular(m)
        R = recurring(B)
        for n in range(4096):
            expected = n > 0 and (n % m != 0 or n//m in dd or (n % (2*m) == 0 and n//(2*m) in dd))
            ok(R.accepts(n) == expected, n, m, expected)
        ans = decision(R)
        ok(ans['ordinary_gap'] == 2 and not ans['universal'], m, ans)
        ok(not solve([A, B])['universal'])
        if m in (2, 3, 5, 6, 12):
            print('modular', m, 'input states', len(B.rows), 'profile states',
                  len(R.rows), 'obstruction', ans['failure'])
    # An infinite sparse automatic set with no recurring positive distance.
    powers = DFA(((0, 1), (1, 2), (2, 2)), frozenset({1}))
    ok(not solve([powers])['ordinary_syndetic'])
    for filename, machines in [('parity.json', [A]), ('mod3.json', [modular(3)])]:
        with open(filename, encoding='utf-8') as stream:
            ok(json.load(stream) == json.loads(json.dumps([M.data() for M in machines])))


def direct(D):
    # Independent suffix test. This can take exponentially many steps.
    seen, P = set(), frozenset(D.final)
    while P not in seen:
        if len(P) == len(D.rows):
            return True
        seen.add(P)
        P = frozenset(i for i, row in enumerate(D.rows) if P.intersection(row))
    return False


def automata():
    total, moduli = 0, 0
    for b, N in ((2, 1), (2, 2), (2, 3), (3, 2)):
        for t in product(range(N), repeat=b*N-1):
            w = (0,) + t
            rows = tuple(w[i:i+b] for i in range(0, b*N, b))
            for mask in range(0, 1 << N, 2):
                D = minimal(DFA(rows, frozenset(i for i in range(N) if mask >> i & 1)))
                total += 1
                ans = decision(D)
                ok(ans['ordinary_syndetic'] == direct(D))
                if ans['ordinary_syndetic']:
                    hits = [0] + [n for n in range(1, 512) if D.accepts(n)]
                    gap = max(j-i for i, j in zip(hits, hits[1:]))
                    ok(ans['ordinary_gap'] == gap, D, ans, gap)
                finite = True
                for d in range(1, 17):
                    P = product_graph(D, d, 0)
                    bare = direct(P)
                    ok(bare == (obstruction(P) is None))
                    moduli += 1
                    finite &= bare
                ok(ans['universal'] == finite, D, ans, finite)
    print('small leading-zero automata', total, 'independent modulus checks', moduli)


def exact_modulus():
    count = 0
    for b in range(2, 8):
        for N in range(2, 11):
            for d in range(2, N+1):
                if gcd(b, d) != 1:
                    continue
                D = explore(b, 0, lambda z, e: (z*b+e) % d, bool)
                ok(len(D.rows) == d and not decision(D)['universal'])
                count += 1
            r = N-1
            P = explore(b, r, lambda z, e: 0 if e else min(r, z+1), lambda z: z < r)
            ok(len(P.rows) == N)
            ok(obstruction(product_graph(P, 1, r)) is not None)
            ok(obstruction(product_graph(P, 1, r-1)) is None)
            count += 1
    print('sharpness examples', count)


if __name__ == '__main__':
    samples()
    automata()
    exact_modulus()
    print('All checks passed.')
