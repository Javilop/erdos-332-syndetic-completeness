"""Independent finite tests of the regular algorithm and of the sharp examples."""
from itertools import product
from math import lcm
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location('regular', Path(__file__).with_name('regular.py'))
regular = importlib.util.module_from_spec(spec)
spec.loader.exec_module(regular)
classify = regular.classify


def ladder(b, q):
    """Absolute position arbitrary. Pairs at least 2b-1, triples with gaps n,q-1."""
    assert 1 <= b <= q <= 2*b-1
    second, done, dead = 2*b, 2*b+q-1, 2*b+q
    zero = [0] + [min(t+1, 2*b-1) for t in range(1, 2*b)]
    one = [1] + [done if t == 2*b-1 else second if t < q else dead
                 for t in range(1, 2*b)]
    for i in range(q-1):
        zero.append(second+i+1 if i < q-2 else dead)
        one.append(done if i == q-2 else dead)
    return zero+[dead, dead], one+[dead, dead], {done}


def brute(z, o, final):
    # A shift of size N is on the initial zero cycle. Enumerate the next N
    # shifts, then run each possible word directly. No graph routine is used.
    n = len(z)
    starts = set()
    a = 0
    for i in range(2*n):
        if i >= n:
            starts.add(o[a])
        a = z[a]

    def word(gaps):
        for state in starts:
            for d in gaps:
                for _ in range(d-1):
                    state = z[state]
                state = o[state]
            if state in final:
                return True
        return False

    # Every arbitrarily long zero run can be shortened to between N and 2N-1.
    # A shortest positive-length path to a final state has at most N edges.
    if not any(word([d]) for d in range(n+1, 2*n+1)):
        ok = any(word(deltas) for j in range(2, n+1)
                 for deltas in product(range(n+1, 2*n+1), repeat=j))
        return {"case": "bounded for each input" if ok else "not sufficient",
                "uniform": None}

    period = lcm(*range(1, n+1))
    candidates = []
    for span in range(1, 3*n+period):
        if word([span]):
            candidates.append((span, span))
        # A non-pair can be trapped only if its minimum step is below width.
        if span <= 2*n-2:
            for mask in range(1, 1 << (span-1)):
                xs = [0] + [k+1 for k in range(span-1) if mask >> k & 1] + [span]
                steps = [v-u for u, v in zip(xs, xs[1:])]
                if word(steps):
                    candidates.append((min(steps), span))
    def passes(k, first):
        return all(any(lo >= j and hi < j+k for lo, hi in candidates)
                   for j in range(first, n+period+1))
    b = next(k for k in range(1, n+1) if passes(k, k))
    q = next(k for k in range(1, n+1) if passes(k, 1))
    return {"case": "uniform", "uniform": q, "pair_threshold": b}


def main():
    count = 0
    cases = {}
    for n in range(1, 4):
        for edges in product(range(n), repeat=2*n):
            z, o = edges[:n], edges[n:]
            for mask in range(1 << n):
                f = {j for j in range(n) if mask >> j & 1}
                truth = brute(z, o, f)
                actual = classify(z, o, f)
                assert actual == truth, (edges, f, truth, actual)
                cases[actual["case"]] = 1 + cases.get(actual["case"], 0)
                count += 1
    assert len(cases) == 3 and count == 5898
    print("PASS all", count, "DFAs on one to three states", cases)
    k = 0
    for b in range(1, 15):
        for q in range(b, 2*b):
            assert classify(*ladder(b, q)) == {
                "case":"uniform", "uniform":q, "pair_threshold":b}
            k += 1
    print("PASS", k, "sharp cases at all intermediate values")
    # At b = 6 the common pair threshold is 6. The answer can be any of 6..11.
    assert [classify(*ladder(6, q))["uniform"] for q in range(6,12)] == list(range(6,12))


if __name__ == "__main__":
    main()
