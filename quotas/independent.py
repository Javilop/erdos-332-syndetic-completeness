"""Independent finite checks for QUOTAS. Pure Python 3.10+.

alpha() is the finite test. It makes no decision about an infinite tail.
"""
from itertools import combinations
from random import Random


def require(condition):
    if not condition:
        raise AssertionError("finite check failed")


def alpha(points, forbidden):
    """Integer DP on the last max(forbidden) sites, processing points in order."""
    F = frozenset(forbidden)
    if not F:
        return len(points)
    require(min(F) > 0)
    width = max(F)
    weights = {(): 0}
    prev = -1
    for x in points:
        require(x > prev)
        prev = x
        nxt = {}
        for active, score in weights.items():
            kept = tuple(y for y in active if x-y <= width)
            nxt[kept] = max(score, nxt.get(kept, -1))
            if all(x-y not in F for y in kept):
                key = kept + (x,)
                nxt[key] = max(score+1, nxt.get(key, -1))
        weights = nxt
    return max(weights.values())


def brute(points, F):
    for k in range(len(points), -1, -1):
        for chosen in combinations(points, k):
            if all(y-x not in F for x, y in combinations(chosen, 2)):
                return k
    raise AssertionError


def unpair(n):
    from math import isqrt
    s = isqrt(n)
    r = n - s*s
    return (r, s) if r < s else (s, r-s)


def paint(count):
    # Value at zero is included.
    out = []
    t = 0
    while len(out) < count:
        colour = unpair(t)[0]+1
        out.extend([0] + [colour]*colour)
        t += 1
    return out[:count]


def edge(t, colour):
    x, y = unpair(unpair(t)[0])
    x += 1
    y += 1
    return (x,y) if colour[x] != colour[y] else (1,2)


def grid(length, colour):
    low = t = j = a = 0
    while j < length:
        x, y = edge(t, colour)
        stop = low+(t+1)*(low+1)
        while j < min(length, stop):
            u = a + x
            v = u + 2*j + 1
            w = v + y
            yield t, (a,u,v,w)
            a = w + 2*j + 2
            j += 1
        t += 1
        low = stop


def check_capacity():
    rng = Random(332)
    for k in range(2500):
        points = sorted(rng.sample(range(48), rng.randrange(13)))
        F = {i for i in range(1,14) if rng.getrandbits(1)}
        require(alpha(points,F) == brute(points,F))
    print("PASS 2500 prefix graph optima vs exhaustive search")


def check_code():
    colour = paint(10000)
    require(colour[:10] == [0,1,0,1,0,2,2,0,2,2])
    old = run = None
    for c in colour:
        run = run+1 if c == old else 1
        require(run <= max(1,c))
        old = c
    pending = 0
    for t in range(12):
        length = (t+1)*(pending+1)
        require(length >= (t+1)*pending)
        pending += length
    for j,(t,(a,b,c,d)) in enumerate(grid(20000, colour)):
        x,y = edge(t,colour)
        require((b-a,d-c) == (x,y) and colour[x] != colour[y])
        require(c-b == 2*j+1)
        require(0 <= a < b < c < d)
    print("PASS colours, stage lengths and 20000 quartets")


def check_graph():
    # Every simple graph on five vertices. Check the admissible omissions
    # directly from the 4 choices of a deletion in every edge quartet.
    V = range(1,6)
    edges = list(combinations(V,2))
    options = []
    for x,y in edges:
        p = [0,x,x+100,x+100+y]
        options.append([{v-u for u,v in combinations(B,2) if v-u <= 5}
                        for B in combinations(p,3)])
    for bits in range(1 << len(edges)):
        H = [j for j in range(len(edges)) if (bits>>j)&1]
        for mask in range(32):
            T = {x for x in V if (mask>>(x-1))&1}
            expected = not any(set(edges[j]) <= T for j in H)
            observed = all(any(S.isdisjoint(T) for S in options[j]) for j in H)
            require(expected == observed)
    print("PASS all 32768 graph / missing-set pairs on five vertices")


if __name__ == "__main__":
    check_capacity()
    check_code()
    check_graph()
