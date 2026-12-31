"""Exact finite objective in PRICES, Section 8. This does not decide the limits.

terms is a list of (anchor, length, values). values maps binary strings of
that length to their integer or rational prices, with leftmost bit earliest
(use the integer represented by the string as index). Multiple contributions
at a single anchor are allowed. Nonnegative lambda, row weights and prefix
aggregation have already been absorbed into the values.
"""
from itertools import product
from random import Random


def maximum(forbidden, terms):
    F = frozenset(forbidden)
    if any(type(x) is not int or x <= 0 for x in F):
        raise ValueError("use positive integer distances")
    stop = H = 0
    by_end = {}
    for x,s,values in terms:
        if type(x) is not int or x < 0 or type(s) is not int or s < 1 or len(values) != 1 << s:
            raise ValueError("invalid anchor, length or price table")
        by_end.setdefault(x+s-1,[]).append(((1<<s)-1,values))
        stop = max(stop,x+s)
        H = max(H,s-1)
    H = min(stop,max(H,max(F,default=0)))
    mask = (1<<H)-1
    forbidden_bits = sum(1 << (d-1) for d in F if d < stop)
    states = {0:0}
    for x in range(stop):
        nxt = {}
        for history,price in states.items():
            for bit in (0,1):
                if bit and history & forbidden_bits:
                    continue
                new = history*2 + bit
                score = price + sum(t[new & keep] for keep,t in by_end.get(x,()))
                key = new & mask
                if key not in nxt or score > nxt[key]:
                    nxt[key] = score
        states = nxt
    return max(states.values())


def slow(F,terms):
    stop = max((x+s for x,s,_ in terms),default=0)
    scores = []
    for word in product("01",repeat=stop):
        ones = [i for i,b in enumerate(word) if b == "1"]
        if any(j-i in F for i in ones for j in ones if j > i):
            continue
        scores.append(sum(t[int("".join(word[x:x+s]),2)] for x,s,t in terms))
    return max(scores)


def check():
    rng = Random(332016)
    for _ in range(600):
        F = {d for d in range(1,11) if rng.getrandbits(1)}
        terms = []
        for j in range(rng.randrange(9)):
            s = rng.randrange(1,5)
            terms.append((rng.randrange(11-s),s,[rng.randrange(10) for _ in range(1<<s)]))
        if maximum(F,terms) != slow(F,terms):
            raise AssertionError((F,terms))
    print("PASS 600 weighted optimization checks against all admissible words")


if __name__ == "__main__":
    check()
