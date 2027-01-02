"""Finite checks for Two lists and recurring differences. Python 3.10+.

This independent calculation is separate from Lean. No network, external
libraries, generated proof data, or calls to the Lean definitions.
"""
from functools import lru_cache
from itertools import combinations
from random import Random


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def samples(xs):
    return [s for n in range(1, len(xs)+1) for s in combinations(xs, n)]


def differences(xs, ys):
    return sorted({x-y for x in xs for y in ys})


def biggest(ds):
    return max((b-a for a, b in zip(ds, ds[1:])), default=0)


@lru_cache(maxsize=256)
def parts(xs):
    out = []
    for i, a in enumerate(xs):
        for j in range(i, len(xs)):
            jumps = []
            if i:
                jumps.append(a-xs[i-1])
            if j+1 < len(xs):
                jumps.append(xs[j+1]-xs[j])
            out.append((xs[j]-a, min(jumps, default=None)))
    return out


def exterior(xs, ys, c):
    for w, g in parts(xs):
        for t, f in parts(ys):
            if g is None and f is None:
                continue
            if (g is None or g > t+c) and (f is None or f > w+c):
                return False
    return True


def initial(xs):
    return tuple((x, x) for x in xs)


def choices(a, b, c, shortest=True):
    for row, other, flip in ((a, b, False), (b, a, True)):
        bound = c+(min if shortest else max)(v-u for u, v in other)
        for j in range(len(row)-1):
            p, q = row[j]
            r, s = row[j+1]
            if r-q <= bound:
                new = row[:j]+((p, s),)+row[j+2:]
                yield (other, new) if flip else (new, other)


def greedy(xs, ys, c, shortest=True):
    a, b = initial(xs), initial(ys)
    while len(a)+len(b) > 2:
        step = next(choices(a, b, c, shortest), None)
        if step is None:
            return False
        a, b = step
    return True


@lru_cache(None)
def all_orders(a, b, c):
    """Bit 0 means stuck. Bit 1 means success. Both would refute confluence."""
    if len(a)+len(b) == 2:
        return 2
    mask = 0
    for p, q in choices(a, b, c):
        mask |= all_orders(p, q, c)
    return mask or 1


def reach(xs, c):
    """Brute force over every pair of sublists. Allows marks on both lists."""
    lists = samples(xs)
    valid = sorted((x[0]-y[-1], x[-1]-y[0]) for x in lists for y in lists
                   if greedy(x, y, c))
    r = 0
    for opening, end in valid:
        if opening > r:
            break
        r = max(r, end)
    return r


def finite_checks():
    normal = [s for s in samples(range(6)) if s[0] == 0]
    pairs = passes = states = 0
    for c in range(1, 5):
        for x in normal:
            for y in normal:
                mask = all_orders(initial(x), initial(y), c)
                ok = exterior(x, y, c)
                require(mask == (2 if ok else 1), ('join order', x, y, c, mask))
                if ok:
                    ds = differences(x, y)
                    require(ds[0] == x[0]-y[-1] and ds[-1] == x[-1]-y[0]
                            and biggest(ds) <= c, ('hulls', x, y, c))
                    passes += 1
                pairs += 1
        states += all_orders.cache_info().currsize
        all_orders.cache_clear()
    print('PASS all join orders and exterior test', pairs, 'cases,', states,
          'states,', passes, 'successful pairs checked against the actual offsets')
    steps = 0
    for s in samples(range(6)):
        for c in (1, 2, 3):
            r = reach(s, c)
            ds = differences(s, s)
            require(all(any(z <= d < z+c for d in ds) for z in range(-r, r+1)),
                    ('finite reach', s, c, r))
            steps += 1
    print('PASS exact finite reach on all pairs of sublists of each sample', steps)
    require(reach((0, 3, 6, 9), 3) == 9 and reach((0, 3, 6, 9), 2) == 0, 'lattice')
    require(reach((0, 1, 20, 22, 100, 103), 2) <= 2, 'isolated pairs')
    x, y = (11, 13, 19, 21), (0, 4)
    require(greedy(x, y, 2) and not greedy(x, x, 2) and not greedy(y, y, 2)
            and differences(x, y) == list(range(7, 22, 2)), 'diagram')
    a, b = (0, 3), (0, 1, 6)
    require(not greedy(a, b, 2) and greedy(a, b, 2, shortest=False)
            and biggest(differences(a, b)) == 3, 'shortest is necessary')
    require(greedy((0, 3), (0,), 3) and biggest(differences((0, 3), (0,))) > 2,
            'one extra unit is unsafe')
    require(greedy((11, 13), (0,), 2) and
            reach((0, 11, 13), 2) == 2 and
            not any(3 <= d < 5 for d in differences((0, 11, 13), (0, 11, 13))),
            'cannot ignore opening')
    print('PASS lattice, isolated pairs, two-list diagram and three bad-rule controls')


def weight(i, c):
    return c if i == 0 else (c-1)*(1 << i)+2


def nominal(i, c):
    return sum(weight(j, c) for j in range(i-2, -1, -2))


def make(i, c, mode, rng):
    if i < 2:
        return (0,)
    p, q = make(i-2, c, mode, rng), make(i-2, c, mode, rng)
    delta = 2*max(0, i-3)
    t = {'zero': 0, 'high': delta, 'random': rng.randint(0, delta),
         'even': 2*rng.randint(0, delta//2)}[mode]
    span = nominal(i, c)+t
    jump = span-q[-1]-p[-1]
    require(c <= jump <= nominal(i-1, c)+c, ('node', i, c, t, jump))
    return p+tuple(v+span-q[-1] for v in q)


def rows():
    rng = Random(332_20270102)
    count = layers = 0
    for c in (2, 3, 4, 10, 23):
        H = previous = 0
        for n in range(1, 8):
            length = (c-1)*4**n+4*n-c
            require(length == nominal(2*n, c)+nominal(2*n+1, c), 'nominal')
            require(H <= previous and (H == 0 or H >= c), 'layer join')
            if c % 2 == 0:
                require(H % 2 == (n-1) % 2 and length % 2 == 0, 'parity')
            for mode in ('zero', 'high', 'random', 'even'):
                for j in {0, 1, 4**n//2, 4**n-1}:
                    g = H+j*length
                    y = make(2*n+1, c, mode, rng)
                    x = tuple(t+y[-1]+g for t in make(2*n, c, mode, rng))
                    require(greedy(x, y, c), ('rows', c, n, mode))
                    ds = differences(x, y)
                    require(ds[0] == g and ds[-1] >= g+length and biggest(ds) <= c,
                            ('span', c, n, mode))
                    marks = sorted(set(x+y))
                    require(min(b-a for a,b in zip(marks, marks[1:])) >= c, 'spacing')
                    if c % 2 == 0 and mode == 'even':
                        require(all(d % 2 == H % 2 for d in ds), 'mixed parity')
                        require(all(z % 2 == 0 for z in y), 'left parity')
                    count += 1
            previous = H+4**n*length
            H = previous-1
            layers += 1
    print('PASS variable rows, exact gaps, perturbed spans, schedules and parity',
          count, 'packets in', layers, 'layers')


if __name__ == '__main__':
    finite_checks()
    rows()
