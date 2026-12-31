"""Finite version of the distance-band interpolation lemma.

A level is (cell length, jump in cells, radius of the narrow band).
All tests use integer arithmetic. The verifier checks the output without
reconstructing the recursive coloring.
"""
from fractions import Fraction
from itertools import combinations
from random import Random


def require(condition):
    if not condition:
        raise ValueError("invalid level or certificate")


def parameters(levels):
    previous = 0
    data = []
    for length, jump, radius in levels:
        require(all(type(v) is int for v in (length, jump, radius)))
        require(jump >= 2 and radius >= 0)
        margin = max(previous, radius)
        require(2 * margin < length)
        data.append((length, jump, margin))
        previous = (jump+1) * length
    return data


def retained(points, length, margin):
    """Choose an offset minimizing the number in either boundary strip.

    For a fixed point x, bad offsets modulo L form the integer interval
    [x-margin+1, x+margin]. An optimum occurs just past some such interval
    or at offset zero. No loop over all L residues is needed.
    """
    offsets = {0} | {(x + margin + 1) % length for x in points}
    def survives(x, offset):
        return margin <= (x - offset) % length < length - margin
    cut = max(sorted(offsets), key=lambda o: sum(survives(x, o) for x in points))
    keep = {x for x in points if survives(x, cut)}
    require((len(points)-len(keep)) * length <= 2 * margin * len(points))
    return cut, keep


def build(points, layers):
    """Produce a coloring on the narrow graph and a broad clique of equal size."""
    if not points:
        return {}, ()
    if not layers:
        return {x: 0 for x in points}, (min(points),)
    length, jump, cut = layers[-1]
    blocks = {}
    for x in points:
        blocks.setdefault((x-cut)//length, set()).add(x)
    pieces = {i: build(sub, layers[:-1]) for i, sub in blocks.items()}
    clique = max((q + pieces.get(i+jump, ({}, ()))[1]
                  for i, (_, q) in pieces.items()), key=len)
    colors = {}
    for i, (c, _) in pieces.items():
        for x, v in c.items():
            colors[x] = len(clique) - 1 - v if (i // jump) % 2 else v
    return colors, clique


def interpolate(points, levels):
    points = set(points)
    layers, keep = [], points.copy()
    for length, jump, margin in parameters(levels):
        cut, valid = retained(points, length, margin)
        layers.append((length, jump, cut))
        keep.intersection_update(valid)
    return build(keep, layers)


def verify(points, levels, colors, clique):
    points = set(points)
    params = parameters(levels)
    loss = sum((Fraction(2 * m, length) for length, _, m in params), Fraction(0))
    require(set(colors) <= points and set(clique) <= set(colors))
    require(len(colors) >= (1-loss) * len(points))
    require(len(set(clique)) == len(clique))
    require(all(type(v) is int and 0 <= v < len(clique) for v in colors.values()))
    for x, y in combinations(colors, 2):
        if any(abs(abs(x-y)-length*jump) <= radius for length, jump, radius in levels):
            require(colors[x] != colors[y])
    for x, y in combinations(clique, 2):
        require(any(abs(abs(x-y)-length*jump) <= length for length, jump, _ in levels))
    return len(colors), len(clique)


def shrink(points, levels):
    colors, clique = interpolate(points, levels)
    verify(points, levels, colors, clique)
    return colors, clique


def test():
    # Exhaust every subset of an interval, then use widely separated scales.
    for mask in range(1 << 14):
        points = {i for i in range(14) if mask >> i & 1}
        shrink(points, [(3, 2, 1)])
    rand = Random(31)
    multi = [(17, 3, 1), (1024, 4, 2), (100003, 5, 3)]
    for _ in range(600):
        points = set()
        for _ in range(rand.randint(2, 35)):
            points.add(sum(L * jump * rand.randrange(-3, 4) + rand.randint(-r, r)
                           for L, jump, r in multi))
        shrink(points, multi)
    # Complete graphs via subset sums require all 2^k colors. The jump of
    # a higher level surrounds the lower scales in the broad clique graph.
    levels = [(100, 3, 1), (100000, 2, 300), (10**8, 2, 200300)]
    points = {0}
    for l, j, _ in levels:
        points |= {x+l*j for x in points}
    colors, clique = shrink(points, levels)
    require(len(clique) == 8 and len(set(colors.values())) == 8)
    # Ensure a wrong coloring and a fake clique are really rejected.
    for c, q in [({0: 0, 6: 0}, (0,)), ({0: 0, 1: 1}, (0, 1))]:
        try:
            verify(set(c), [(3, 2, 1)], c, q)
        except ValueError:
            continue
        raise AssertionError("altered certificate passed")
    print("PASS 16384 exhaustive sets, 600 multiscale sets, 8-color example and 2 rejections")


if __name__ == "__main__":
    test()
