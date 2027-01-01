"""Independent finite window calculation for TAIL.

Give all occupied natural sites up to but excluding end, or just those in
[offset+radius,end). Missing sites there are treated as empty. Output
in this mode only concerns one window. Use prefix and cycle binary strings instead
for an infinite ultimately periodic set. The integer end
defaults to offset+(4*radius**2+2)**3. No arbitrary infinite input is decided.
"""
from functools import lru_cache
import importlib.util
import json
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("prior_scan", HERE.parent / "inspections/scanner.py")
prior = importlib.util.module_from_spec(spec)
spec.loader.exec_module(prior)


def price(r):
    return prior.allowance(r) if r else 1


def scan(radius, sites, offset=0, end=None):
    if any(type(n) is not int or n < 0 for n in (radius, offset)):
        raise ValueError("use natural radius and offset")
    if end is None:
        end = offset + prior.horizon(radius)
    if type(end) is not int or end < 0 or not isinstance(sites, list):
        raise ValueError("use a natural end and an array of sites")
    if any(type(x) is not int or x < 0 for x in sites):
        raise ValueError("all sites must be natural numbers")
    points = sorted({x for x in sites if offset+radius <= x < end})
    r, path = 0, []
    while True:
        m = price(r)
        lo, hi = m, max(radius + 1, m)
        # A longer successful row can always be truncated.
        while lo < hi:
            mid = (lo + hi) // 2
            if prior.strip(points, end, mid, m) is None:
                hi = mid
            else:
                lo = mid + 1
        if lo > radius:
            break
        path.append(lo)
        r = lo
    return dict(radius=radius, offset=offset, end=end,
                first_missing_lengths=path, min_depth=len(path)+1,
                passes_depth_two=len(path)<2)


def brute(r, u, n, a, oracle):
    """Literal chain definition. Uses no binary search or greedy path."""
    a = sorted({i for i in a if u+r <= i < n})

    @lru_cache(None)
    def worst(previous):
        m = price(previous)
        return max([0] + [1+worst(t) for t in range(m, r+1)
                          if not oracle(a, n, t, m)])

    return worst(0)+1


def recursive(sites, n, t, m):
    """Independent left-to-right recursion with no marking choice."""
    if len(sites) < t or (sites and sites[0]+t*(t+3)//2 > n):
        return False
    s = set(sites)

    @lru_cache(None)
    def visit(i, j, blanks):
        if i == t:
            return True
        d = i + 1
        for p in range(j, len(sites)-(t-i)+1):
            y = sites[p]+d
            if y >= n:
                break
            b = 0 if y in s else blanks+1
            if b >= m:
                continue
            q = p+1
            while q < len(sites) and sites[q] <= y:
                q += 1
            if visit(i+1, q, b):
                return True
        return False

    return visit(0, 0, 0)


def periodic(prefix, cycle):
    """Decide the old all-radii comparison and the shifted-left eventual
    comparison on an infinite ultimately periodic input. prefix[0] is A(0)
    when prefix is nonempty. The first cycle bit is A(len(prefix)).
    """
    if any(type(s) is not str or set(s)-set("01") for s in (prefix, cycle)) or not cycle:
        raise ValueError("use binary strings and a nonempty cycle")
    t, p = len(prefix), len(cycle)
    if "1" not in cycle:
        return dict(original_all=False, eventual_depth_two=False, finite=True)
    s = {i for i, bit in enumerate(cycle) if bit == "1"}
    c = sorted({(x-y) % p for x in s for y in s})
    g = max(y-x for x, y in zip(c, c[1:]+[p]))
    h = next((i for i in range(1, p) if i not in c), None)

    def has(j):
        return prefix[j] == "1" if j < t else (j-t) % p in s

    def row(length, m, n):
        # Greedily search at most a finite prefix and one period per query.
        # The state is (unmarked suffix size -> earliest last endpoint).
        state = {0: length-1}
        for d in range(1, length+1):
            nxt = {}
            v = min(state.values())+1
            for x in range(v, min(n-d, max(t, v)+p)):
                if has(x) and has(x+d):
                    nxt[0] = x+d
                    break
            for b, last in state.items():
                if b+1 >= m:
                    continue
                v = last+1
                for x in range(v, min(n-d, max(t, v)+p)):
                    if has(x):
                        nxt[b+1] = x+d
                        break
            if not nxt:
                return False
            state = nxt
        return True

    limit = max(p, t)
    for r in range(20, limit+1):
        # The tail alone fits when there is room to skip the exceptions.
        n = prior.horizon(r)
        if max(t, r)+r*(p+r+1) < n and g <= 20:
            continue
        j = 1
        while price(j) <= r and row(j, 1, n):
            j += 1
        m = price(j)
        if m <= r and not (max(t, r)+r*(p+r+1) < n and g <= m) and not row(r, m, n):
            return dict(original_all=False, fails_at=r, checked_through=r,
                        eventual_depth_two=(h is None or g <= price(h)), spacing=g, first_absent=h)
    return dict(original_all=True, checked_through=limit,
                eventual_depth_two=(h is None or g <= price(h)), spacing=g, first_absent=h)


def periodic_tests():
    grid = "1" + "0"*20
    a = periodic("", grid)
    mask = periodic("", "10"*40 + "0"*120)
    assert a["fails_at"] == 20 and not a["eventual_depth_two"]
    assert mask["spacing"] > 20 and not mask["original_all"]
    b = "".join("1" if x % 21 == 0 or x >= 1000 else "0" for x in range(1002))
    c = "".join("1" if x % 21 == 0 else "0" for x in range(1002, 1023))
    edited = periodic(b, c)
    assert edited["original_all"] and not edited["eventual_depth_two"]
    assert periodic("001", "0")["finite"]
    assert periodic("0"*2000, "01")["original_all"]
    # Huge prefix not needed to check the cases near the C=20 boundary.
    for p in range(1, 41):
        result = periodic("", "1"+"0"*(p-1))
        assert result["spacing"] == p
        assert result["original_all"] == result["eventual_depth_two"] == (p <= 20)
    print("PASS 45 infinite periodic cases, including the two review examples")


def test():
    if not __debug__:
        raise ValueError("assertions required")
    total = 0
    for n in range(1, 11):
        for bits in range(1 << n):
            a = [i for i in range(n) if (bits>>i) & 1]
            for r in range(5):
                for u in (0, 4):
                    d = scan(r, a, u, n)["min_depth"]
                    assert d == brute(r, u, n, a, prior.oracle)
                    total += 1
    print("PASS", total, "exhaustive comparisons with literal chains")
    rng = Random(332016)
    for it in range(250):
        r, u = rng.randrange(17, 40), rng.randrange(100)
        n = r*r + u + r + 73
        a = sorted(rng.sample(range((n-1)//2), rng.randrange(20, 85)))
        a = [2*x for x in a]
        if it%3 == 0:
            a = sorted(set(a+[u+r,u+r+1]))
        got = scan(r, a[::-1]+a+[n], u, n)
        assert got["min_depth"] == brute(r, u, n, a, recursive)
        b = [v for v in a if v >= u+r]
        assert got == scan(r, b, u, n)
        if n-a[-1] > r and b:
            assert got["passes_depth_two"] == prior.scan(r, b)["passes_at_this_radius"]
    print("PASS 250 translated comparisons with the independent recursion")
    for r in (1, 19, 20, 21, 33, 99, 272):
        a = list(range(0, r*r+32*r+400, 21))
        b = a + [1000, 1001]
        assert scan(r, a)["min_depth"] == (2 if r < 20 else 3)
        assert scan(r, b)["passes_depth_two"]
        if r < 100:
            assert prior.scan(r, b)["passes_at_this_radius"]
    a = list(range(0, 2700, 21))
    assert scan(1002, a+[1000, 1001]) == scan(1002, a)
    for q in (1, 4, 17, 32, 99):
        r = 2*q+20
        a = [(4*q+40)*j+2*i for j in range(2*r+1) for i in range(q)]
        assert not scan(r, a)["passes_depth_two"]
    for r in (1, 5, 20, 29, 47, 91):
        a = prior.trace(r, set(range(4*r*r)))
        assert scan(r, a)["min_depth"] == 1
    print("PASS 8 finite grid comparisons, 5 near-quarter masks and 6 cubic samples")
    periodic_tests()


if __name__ == "__main__":
    if sys.argv[1:] == ["--test"]:
        test()
    else:
        data = json.load(sys.stdin)
        solve = periodic if "cycle" in data else scan
        print(json.dumps(solve(**data), sort_keys=True))
