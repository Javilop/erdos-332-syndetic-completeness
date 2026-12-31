"""Independent finite checks for the density threshold argument.
Uses only Python's standard library. No finite test decides the infinite theorem.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt

from pathlib import Path
import importlib.util
spec = importlib.util.spec_from_file_location('levels', Path(__file__).with_name('levels.py'))
levels = importlib.util.module_from_spec(spec)
spec.loader.exec_module(levels)
require = levels.require


def stages(k, count):
    """The computable test on page 4. Yield batches without expanding the sites."""
    if k < 2 or count < 0:
        raise ValueError
    shapes = []
    enumeration = all_shapes(k)
    total, last, i = 0, 0, 0
    while i < count:
        shapes.append(next(enumeration))
        for pattern in shapes:
            if i == count:
                return
            i += 1
            q = i * (total + 1)
            first = last + i if total else 0
            stride = pattern[-1] + i
            yield pattern, q, first, stride
            last = first + q * stride - i
            total += q * k


def all_shapes(k):
    diameter = k-1
    while True:
        for middle in combinations(range(1, diameter), k-2):
            yield (0, *middle, diameter)
        diameter += 1


def check_marginals():
    # Integrate over EVERY offset and color, including deleted boundary points.
    # In each case use the true broad clique number as the palette size.
    def clique_number(X, bands):
        for size in range(len(X), 0, -1):
            if any(all(any(abs(abs(x-y)-d) <= w for d, w in bands)
                       for x, y in combinations(C, 2)) for C in combinations(X, size)):
                return size
        return 0
    count = 0
    for X in [(0, 1, 5, 6, 8, 11), (0, 5, 6, 8, 61, 66, 67, 68), (1, 8, 9, 61, 65, 69)]:
        tests = [(3, 2, 1), (30, 2, 2)]
        params = levels.parameters(tests)
        palette = clique_number(X, [(L*q, L) for L, q, _ in tests])
        for r in (1, 2):
            retained = {x: 0 for x in X}
            total = 0
            for offsets in product(*(range(L) for L, _, _ in params[:r])):
                layers = [(L, q, o) for (L, q, _), o in zip(params, offsets)]
                kept = [x for x in X if all(m <= (x-o) % L < L-m
                              for (L, _, m), o in zip(params, offsets))]
                colors, proof = levels.build(kept, layers)
                levels.verify(kept, tests[:r], colors, proof)
                require(len(proof) <= palette)
                for color in range(palette):
                    selected = [x for x in kept if colors[x] == color]
                    require(all(all(abs(abs(x-y) - L*q) > radius
                                    for L, q, radius in tests[:r])
                                for x, y in combinations(selected, 2)))
                    for x in selected:
                        retained[x] += 1
                    total += 1
            # At these small scales the sum bound may be weak. Test the
            # exact product, which follows from independent random offsets.
            probability = Fraction(1, palette)
            for L, _, m in params[:r]:
                probability *= Fraction(L-2*m, L)
            require(all(Fraction(n, total) == probability for n in retained.values()))
            count += total
    return count


def guards():
    # Exhaust every cut on four consecutive intervals of unequal lengths.
    checked = 0
    for lengths in [(1, 2, 5, 7), (3, 4, 4, 6), (2, 3, 4, 9), (4, 4, 5, 5)]:
        cells = [range(sum(lengths[:j]), sum(lengths[:j+1])) for j in range(4)]
        weights = [isqrt(v) for v in lengths]
        lost = [0] * sum(lengths)
        total = 0
        for z in product(*cells):
            total += 1
            pieces = [range(z[j] + weights[j], z[j+1]) for j in range(3)]
            for j in (1, 2):
                for x in cells[j]:
                    if x not in pieces[j-1] and x not in pieces[j]:
                        lost[x] += 1
            for j in (1, 2):
                for t in range(j):
                    if pieces[j] and pieces[t]:
                        require(pieces[j][0] - pieces[t][-1] > weights[j])
        for j in (1, 2):
            bound = Fraction(weights[j-1], lengths[j-1]) + Fraction(weights[j], lengths[j])
            require(all(Fraction(lost[x], total) <= bound for x in cells[j]))
        checked += total
    return checked


def test():
    for k in range(2, 13):
        seen, last, size = [], 0, 0
        for i, (P, q, x, stride) in enumerate(stages(k, 100), 1):
            require(x == (last + i if size else 0))
            require(stride - P[-1] == i and q == i * (size+1))
            require(len(set(P)) == k and min(P) == 0)
            last = x + (q-1)*stride + P[-1]
            size += q*k
            seen.append(P)
        require(len(set(seen)) == 13 and seen.count(seen[0]) == 14)
    endpoint = 0
    for s in range(1, 10):
        require(2**s <= comb(2*s, s) <= 4**s)
        for mask in range(1 << (2*s)):
            if mask.bit_count() > s:
                require(any((mask >> (2*i)) & 3 == 3 for i in range(s)))
            else:
                require(2*s - mask.bit_count() >= s)
            endpoint += 1
    print("PASS 1100 batches,", check_marginals(), "offset-color choices,",
          guards(), "cut configurations,", endpoint, "boundary masks")


if __name__ == "__main__":
    test()
