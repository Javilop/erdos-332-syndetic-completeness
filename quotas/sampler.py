"""Finite passes for SELECT. Python 3.10+, standard library only.

sample(a) takes the ordered sites in a finite prefix of an infinite set.
The positions it returns are guesses. Theorem 1 proves their pointwise
stabilization as the prefix grows. This program never claims stabilization.
"""
from bisect import bisect_left
from itertools import combinations


def shape(stage, sparse):
    bit = stage & -stage
    if sparse:
        return (0, bit.bit_length())
    odd = stage // bit
    return tuple(i for i in range(odd.bit_length()) if (odd >> i) & 1)


def sample(a, sparse=False, g=None, delay=None):
    """Return one pass as a tuple. Set sparse=True for the variant on page 7.

    g must then be a total function on nonnegative integers. The optional
    growth floor can be expensive. With the default g it costs nothing.
    In the ordinary version delay(s) is the trial start floor on page 6.
    """
    a = tuple(a)
    if any(type(x) is not int or x < 0 for x in a) or any(
        x >= y for x, y in zip(a, a[1:])
    ):
        raise ValueError("use strictly increasing nonnegative integers")
    if g is not None and not sparse:
        raise ValueError("growth floors apply only to the sparse version")
    if delay is not None and sparse:
        raise ValueError("use trial delays only in the all-shapes variant")
    out = []
    sites = frozenset(a)
    stage, start = 1, 0
    while start < len(a):
        if delay is not None:
            pad = max(0, delay(stage) - len(out))
            out.extend(a[start:start + pad])
            start += pad
            if start >= len(a):
                break
        pattern = shape(stage, sparse)
        k = stage * (len(out) + 1)
        gap = stage if sparse else 1
        floor = max(map(g, range(len(out) + 2*k + 1))) if g is not None else 0
        lower = max(floor, out[-1] + gap if out else 0)
        start = bisect_left(a, lower, start)
        if start == len(a):
            break
        block = []
        if k * len(pattern) <= len(a) - start:
            for i in range(start, len(a)):
                x = a[i]
                if x < lower or not all(x + d in sites for d in pattern):
                    continue
                block.extend(x + d for d in pattern)
                lower = block[-1] + gap
                if len(block) == k * len(pattern):
                    break
        if len(block) == k * len(pattern):
            out.extend(block)
        else:
            out.append(a[start])
        start = bisect_left(a, out[-1] + 1, start + 1)
        stage += 1
    return tuple(out)


def brute(a, sparse):
    """Tiny independent oracle. Enumerate all choices of starts."""
    src = list(a)
    out = []
    for s in range(1, len(a) + 1):
        m, power = s, 0
        while m % 2 == 0:
            power += 1
            m //= 2
        p = [0, power+1] if sparse else [
            j for j, c in enumerate(bin(m)[2:][::-1]) if c == "1"
        ]
        step = s if sparse else 1
        if out:
            src = [x for x in src if x >= out[-1] + step]
        if not src:
            break
        need = s * (len(out)+1)
        choices = combinations(src, need) if need * len(p) <= len(src) else ()
        for starts in choices:
            if all(x + p[-1] + step <= y for x, y in zip(starts, starts[1:])):
                b = [x+d for x in starts for d in p]
                if set(b) <= set(src):
                    out.extend(b)
                    break
        else:
            out.append(src[0])
    return tuple(out)


def check(test):
    if not test:
        raise AssertionError("finite check failed")


def test():
    count = 0
    for bits in range(1 << 13):
        a = tuple(i for i in range(13) if bits >> i & 1)
        for sparse in (False, True):
            check(sample(a, sparse) == brute(a, sparse))
            count += 1
    check(shape(1, False) == (0,) and shape(3, False) == (0, 1))
    check(shape(10, False) == (0, 2) and shape(8, True) == (0, 4))
    # A finite pass genuinely needs to be revised. In the shorter input
    # the first search fails. The longer input starts with the pair 3,4.
    check(sample([0, 3], True)[0] == 0)
    check(sample([0, 3, 4], True)[0] == 3)
    for sparse in (False, True):
        big = sample(range(4096), sparse)
        check(big == tuple(sorted(set(big))) and len(big) > 160)
    g = lambda i: (i * 13) % 97 + i
    thin = sample(range(4000), True, g)
    check(len(thin) > 12 and all(x >= g(i) for i, x in enumerate(thin)))
    revisions = 0
    for bits in range(1 << 8):
        a = tuple(i for i in range(8) if bits >> i & 1) + tuple(range(11, 35, 2)) + tuple(range(47, 139))
        guesses = ()
        changes = [0] * len(a)
        for n in range(1, len(a) + 1):
            t = sample(a[:n], delay=lambda s: (1 << s) - 1)
            if len(t) >= len(guesses):
                for i, old in enumerate(guesses):
                    if old != t[i]:
                        changes[i] += 1
                guesses = t
        check(all(value <= i for i, value in enumerate(changes)))
        revisions += sum(changes)
    check(revisions > 0)
    sharp = 0
    for m in range(1, 41):
        for b in range(41):
            x = (1 + 2*b // m) * m
            ds = [abs(d-b) if d <= x else d+b for d in range(m, x+4*m, m)]
            check(x-b in ds and x+m+b in ds and not any(x-b < d < x+m+b for d in ds))
            sharp += 1
    print(f"PASS {count} finite passes vs exhaustive search, revision, "
          f"growth floor, {revisions} budgeted site changes and {sharp} sharpness cases")


if __name__ == "__main__":
    test()
