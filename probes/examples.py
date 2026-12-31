"""Finite stress tests independent of the Lean proof. Standard Python 3.10+."""
from itertools import combinations


def differences(f):
    return {y-x for x in f for y in f if x < y}


def run(d, m):
    return any(all(a+j in d for j in range(m)) for a in d)


def digits(x):
    while x:
        x, r = divmod(x, 3)
        if r == 2:
            return False
    return True


def split(x):
    """Balanced ternary, independently of the finite-fan induction in Lean."""
    a, b, q = 0, 0, 1
    while x:
        x, r = divmod(x, 3)
        if r == 1:
            a += q
        if r == 2:
            b += q
            x += 1
        q *= 3
    return a, b


def assemble(d, m):
    # T is the positive integers with the powers of five removed.
    f = set()
    for delta in range(d, d+m):
        g = set(split(delta))
        q = 1
        while q <= 2 * max(f | g):
            q *= 3
        t = 1
        while t <= q:
            t *= 5
        v = (t + 2*q) // q * q
        a, b = split(v // q)
        assert v == q * (a-b)
        f = {b*q+x for x in f} | {a*q+y for y in g}
    assert len(f) == 2*m and all(digits(x) for x in f)
    dif = differences(f)
    assert set(range(d, d+m)) <= dif
    p = 1
    while p <= max(dif):
        assert p not in dif
        p *= 5
    return f


def tests():
    c = [x for x in range(41) if digits(x)]
    assert len(c) == 16 and not any(x+z == 2*y for x,y,z in combinations(c, 3))
    count, samples = 0, 0
    for m in range(1, 4):
        fs = [f for k in range(2, 2*m+1) for f in combinations(c, k)
              if run(differences(f), m)]
        assert fs
        samples += len(fs)
        for q in range(1, 8):
            for mask in range(1, 1 << q):
                a = {x for x in range(q) if mask >> x & 1}
                diff = {(x-y) % q for x in a for y in a}
                if not all(any((i+j) % q in diff for j in range(m)) for i in range(q)):
                    continue
                # Independently try all actual shifts modulo q.
                good = set()
                for f in fs:
                    pattern = tuple(sorted(x % q for x in f))
                    if pattern not in good:
                        assert any(sum((x+s) % q in a for x in pattern) >= 2 for s in range(q))
                        good.add(pattern)
                    count += 1
        if m == 2:
            for f in fs:
                d = differences(f)
                assert any(x % 2 for x in d)
                assert all(any(x < l or x >= 2*l for x in d) for l in range(1, 42))
    for m in range(1, 31):
        assemble(126, m)
        for r in (0, 3, 10**5):
            s = r+m+1
            u = set()
            for n in range(18):
                u.update(range(s, s+n+1))
                s = 4*(s+n+m+1)
            assert all(x+y not in u and abs(x-y) not in u
                       for x in u for y in u if abs(x-y) < m)
    print("PASS", samples, "eligible samples,", count, "periodic cases,",
          "odd and dyadic examples, 30 gluings, 90 band checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    tests()
