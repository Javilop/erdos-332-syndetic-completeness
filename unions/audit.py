"""Independent test on periodic examples using a subtraction automaton.

The automaton is constructed directly from representations by pairs of integers.
It does not use a decomposition of D, shared digits, or modular fullness.
Positive differences suffice because D is symmetric. See README.md.
"""
import importlib.util
from itertools import product, combinations_with_replacement
from collections import deque
from pathlib import Path
from random import Random

spec = importlib.util.spec_from_file_location('unions', Path(__file__).with_name('unions.py'))
rule = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rule)


def automaton(levels, initial=0):
    """Return membership and bounded-gap tests for ordinary and infinite representations."""
    k = len(levels[0][1])
    assert 0 <= initial < len(levels)
    phases = list(range(1, len(levels))) + [initial]
    states = {(t, i, j, c) for t in range(len(levels))
              for i, j, c in product(range(k), range(k), range(2))}
    arrows = {s: [set() for _ in range(levels[s[0]][0])] for s in states}
    marked = {s: set() for s in states}
    for s in states:
        t, i, j, c = s
        b, E = levels[t]
        for x, y in product(E[i], E[j]):
            raw = x-y-c
            nxt = (phases[t], i, j, int(raw < 0))
            d = raw + (b if raw < 0 else 0)
            arrows[s][d].add(nxt)
            if d == 0 and (x or y):
                marked[s].add(nxt)

    def back(seeds):
        # Nodes with a finite path of output zeros to the given set.
        a = set(seeds)
        while True:
            new = a | {s for s in states if arrows[s][0] & a}
            if new == a:
                return a
            a = new

    ordinary = back(s for s in states if s[3] == 0)
    # A nonzero input digit can still be placed and the subtraction can finish.
    useful = back(s for s in states if marked[s] & ordinary)
    while True:
        # Keep exactly the paths that can delay this event arbitrarily long.
        surviving = {s for s in useful if arrows[s][0] & useful}
        if useful == surviving:
            break
        useful = surviving

    root = frozenset(s for s in states if s[0] == 0 and s[3] == 0)

    def step(Q, d):
        return frozenset(a for s in Q for a in arrows[s][d])

    def accepts(n, recurring=True):
        Q, t = root, 0
        while n:
            n, d = divmod(n, levels[t][0])
            Q, t = step(Q, d), phases[t]
        return bool(Q & (useful if recurring else ordinary))

    def universal(Q, final):
        todo, seen = deque([Q]), {Q}
        while todo:
            S = todo.popleft()
            if not S & final:
                return False
            if S not in seen:
                continue
            for d in range(len(arrows[next(iter(S))])):
                child = step(S, d)
                if not child & final:
                    return False
                # Every word accepted from a subset is accepted from a superset.
                # Nonempty subsets necessarily have the same phase here.
                if child in seen or any(A <= child for A in seen):
                    continue
                seen.difference_update([A for A in seen if child < A])
                seen.add(child)
                todo.append(child)
        return True

    def syndetic(recurring=True):
        Q, seen = root, set()
        while Q not in seen:
            if universal(Q, useful if recurring else ordinary):
                return True
            seen.add(Q)
            # Forget the next low digit. For each high word, some completion suffices.
            Q = frozenset(v for s in Q for row in arrows[s] for v in row)
        return False

    return accepts, syndetic


def masks(b, top=False):
    return [frozenset({0} | {i+1 for i in range(b-2+int(top)) if (w >> i) & 1})
            for w in range(2**(b-2+int(top)))]


def check(seq, cut=0):
    expect = bool(rule.classify(seq[cut:]))
    actual = automaton(seq,cut)[1]()
    assert actual == expect, (seq,cut,expect,actual)
    return int(actual)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    trials = yes = 0
    for b in range(2, 8):
        for size in range(4):
            for E in combinations_with_replacement(masks(b), size):
                yes += check([(b,E)])
                trials += 1
    print('PASS all constant systems up to 3 pieces, bases 2 through 7:',trials,yes)
    # All ordered two-level binary families in the tested range. A piece can
    # include the top digit at one of the two phases.
    count = passed = 0
    pool = [(b,E) for b in (2,3,4) for E in product(masks(b,True),repeat=2)]
    for L, M in product(pool,repeat=2):
        if any(L[0]-1 in L[1][i] and M[0]-1 in M[1][i] for i in range(2)):
            continue
        passed += check([L,M])
        count += 1
    print('PASS all admissible two-level systems with 2 pieces, bases 2 through 4:',count,passed)

    rng = Random(332982)
    varied = npos = 0
    for _ in range(700):
        k, pre, period = rng.randrange(1,4), rng.randrange(4), rng.randrange(1,6)
        omit = [pre+rng.randrange(period) for _ in range(k)]
        seq = []
        for t in range(pre+period):
            b = rng.randrange(2,12)
            E = tuple({0} | {d for d in range(1,b-int(t==omit[i])) if rng.getrandbits(1)}
                      for i in range(k))
            seq.append((b,E))
        npos += check(seq,pre)
        varied += 1
    assert 0 < npos < varied
    print('PASS varying bases, transient levels and nonsimultaneous omissions:',varied,npos)

    # No proof by finite samples. For these periodic tails the automaton
    # determines the entire language, including the infinite zero continuation.
    for n in range(1,8):
        for w in product(range(2),repeat=n):
            assert check([rule.octal(bit) for bit in w]) == int(any(w))
    print('PASS 254 nonempty periodic octal words of length at most 7')
    negative, bounded = automaton([rule.octal(0)])
    positive, good = automaton([rule.octal(1)])
    assert not bounded() and bounded(False) and good()
    # Check the two pure spectra separately, including the witnesses in Sect. 4.
    pure_x, _ = automaton([(8, ({0, 1, 3},))])
    pure_y, _ = automaton([(8, ({0, 2, 4, 6},))])
    assert [n for n in range(29) if not pure_x(n)] == [4, 12, 20, 28]
    assert [n for n in range(0, 29, 2) if not pure_y(n)] == [8, 24]
    Y = {u + 8*v for u, v in product((0, 2, 4, 6), repeat=2)}
    pairs = [(4, 0), (16, 4), (20, 0), (32, 4)]
    assert all(x in Y and y in Y and pure_y(x-y) for x, y in pairs)
    assert [x-y for x, y in pairs] == [4, 12, 20, 28]
    assert all(negative(n) == (pure_x(n) or pure_y(n)) for n in range(4096))
    print('PASS pure spectra separately, including the witnesses in Sect. 4')
    first = next(n for n in range(128) if not negative(n))
    assert first == 29 and negative(29,False) and positive(29)
    for n in range(4096):
        assert negative(n,False) and positive(n)
    # An arbitrary finite prefix, even an all-on prefix, cannot restore recurrence.
    changed, bounded = automaton([rule.octal(1)]*9+[rule.octal(0)],9)
    assert not bounded() and all(negative(n)==changed(n) for n in range(4096))
    print('PASS first missing recurrent difference 29 and 4096 cross-checks')
    try:
        rule.classify([(3, ({0,2},))])
    except ValueError:
        pass
    else:
        raise AssertionError('top-omission guard')
    witness = [(9, ({0,3,5,8},))]
    member, ok = automaton(witness)
    assert not ok(False) and not ok()
    assert all(not member(6*9**k+x, False) for k in range(4) for x in range(9**k))
    print('PASS domain guard and base-nine boundary example')


if __name__ == '__main__':
    main()
