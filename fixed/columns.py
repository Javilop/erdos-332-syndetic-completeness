"""Preassigned finite observations for Erdős #332, standard-library Python.

Bounded simulation only. A successful certificate persists as the time budget
increases. Exhausting the budget cannot establish failure at a depth.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
import importlib.util
import json
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('observer', HERE.parent/'absolute'/'observer.py')
obs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(obs)
bank, pair, split, score = obs.bank, obs.pair, obs.split, obs.score


@lru_cache(maxsize=16384)
def evaln(k, e, n):
    """Mathlib Nat.Partrec.Code.evaln. Only small finite budgets are illustrated."""
    if n >= k:
        return None
    if e < 4:
        return (0, n+1, *split(n))[e]
    w, tag = divmod(e-4, 4)
    f, g = split(w)
    if tag == 0:
        u, v = evaln(k, f, n), evaln(k, g, n)
        return None if u is None or v is None else pair(u, v)
    if tag == 2:
        i = evaln(k, g, n)
        return None if i is None else evaln(k, f, i)
    a, b = split(n)
    if tag == 1:
        if b == 0:
            return evaln(k, f, a)
        i = evaln(k-1, e, pair(a, b-1))
        return None if i is None else evaln(k, g, pair(a, pair(b-1, i)))
    y = evaln(k, w, n)
    if y is None:
        return None
    return b if y == 0 else evaln(k-1, e, pair(a, b+1))


def receipt(t, c, r):
    """Literal FixIssue.receipt on a fixed triple."""
    e, v = split(r)
    j, s = split(v)
    if c == 0:
        return True
    if e > t:
        return False
    if c <= s and evaln(s+1, e, 0) is not None and evaln(s, e, 0) is None:
        return True
    return j <= (1 << t) and c <= (evaln(s, e, pair(t, j)) or 0)


def known(t, stages):
    """Return a certified lower bound on B(t), with a receipt at its endpoint."""
    largest, ticket = 0, 0
    for e in range(t+1):
        for s in range(stages):
            if evaln(s+1, e, 0) is not None:
                if s > largest:
                    largest, ticket = s, pair(e, pair(0, s))
                break
        for j in range((1 << t)+1):
            y = evaln(stages, e, pair(t, j))
            if y is not None and y > largest:
                largest, ticket = y, pair(e, pair(j, stages))
    if not receipt(t, largest, ticket):
        raise ValueError('bad endpoint receipt')
    return largest, ticket


def lower_estimate(t, stages, predicate):
    k, r = known(t, stages)
    best, c = max((score(bank(t+1, c), predicate), c) for c in range(k+1))
    if not receipt(t, c, r):
        raise ValueError('bad winning receipt')
    return k, best, c, r


LEAN = """import FixIssue
open Erdos332.Quota.Law
open Erdos332.Quota.Law.Fixed
#eval IO.println <| toString ((List.range 56).map fun e => (List.range 8).map fun i =>
   ([1, 3, 10, 50] : List ℕ).map fun s =>
    (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) i).getD 10000000)
#eval IO.println <| toString ((List.range 5).map fun t => (List.range 17).map fun c =>
  (List.range 175).map fun r => if receipt (t,c,r) then 1 else 0)
#eval IO.println <| toString ((List.range 6).map fun n => (List.range 12).map fun c => bank (n+1) c)
"""


def cross(lines):
    vals, receipts, layouts = map(json.loads, lines)
    def answer(k, e, n):
        y = evaln(k, e, n)
        return 10000000 if y is None else y
    assert vals == [[[answer(k, e, n) for k in (1, 3, 10, 50)]
                      for n in range(8)] for e in range(56)]
    assert receipts == [[[int(receipt(t, c, r)) for r in range(175)]
                         for c in range(17)] for t in range(5)]
    assert layouts == [[list(map(list, bank(n+1, c))) for c in range(12)]
                       for n in range(6)]
    print('PASS Lean/Python agreement on 1792 evaluations, 14875 receipts and 72 panels')


def cross_lean():
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)/'Sample.lean'
        path.write_text(LEAN)
        output = sp.run(['lean', '-j1', str(path)], stdout=sp.PIPE, text=True, check=True)
        cross(output.stdout.splitlines())


def tests():
    assert known(0, 0) == (0, 0)
    for t in range(5):
        old = (-1, Fraction(-1))
        for s in (0, 1, 3, 5, 10, 40, 100, 265):
            k, val, c, r = lower_estimate(t, s, lambda n: n % 5 in (0, 1, 4))
            assert k >= old[0] and val >= old[1]
            assert all(receipt(t, u, r) for u in range(k+1))
            old = k, val
    # In a cell, no two disjoint sets can both occupy strictly more than half.
    for t in range(5):
        for c in range(21):
            z = bank(t+1, c)
            assert score(z, lambda i: True) == 1
            assert score(z, lambda i: False) == 0
            assert score(z, lambda i: i % 2 == 0) + score(z, lambda i: i % 2 == 1) <= 1
    print('PASS bounded positive receipts, monotone estimates and disjoint tests')


def main():
    parser = ArgumentParser()
    parser.add_argument('--test', action='store_true')
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--budget', type=int, default=128, choices=range(301), metavar='0..300')
    a = parser.parse_args()
    if not __debug__:
        raise RuntimeError('run without optimization')
    if a.lean:
        cross_lean()
    elif a.test:
        tests()
    else:
        print('A = integers congruent to 0, 1 or 4 modulo 5')
        print('t    B lower bound    score lower bound    code    receipt')
        for t in range(5):
            k, f, c, r = lower_estimate(t, a.budget, lambda n: n % 5 in (0, 1, 4))
            print(f'{t}    {k:13}    {str(f):17}    {c:4}    {r}')
        print('Only finite evidence. No claim about the infinite lower limit.')


if __name__ == '__main__':
    main()
