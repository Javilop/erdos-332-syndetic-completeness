"""Finite observations for Erdős problem 332. Python 3.10+, standard library.

literal() follows the Lean indexing, including its deliberately inefficient
coding of legal panels. fit() solves the finite placement problem by dynamic
programming. It does not predict whether a later, longer record will occur.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random


def split(n):
    v = isqrt(n)
    r = n - v*v
    return (r, v) if r < v else (v, r-v)


def pair(x, y):
    return y*y+x if x < y else x*x+x+y


def pattern(i):
    x, y = split(i)
    return (0, *range(x+1, x+y+2))


def plan(t):
    return tuple(pattern(i)*t for i in range(t))


def cell_code(u, code, word):
    for d in word:
        c, code = split(code)
        a, b = split(c)
        x = u + a
        y = x + (d or b+1)
        yield x, y
        u = y+1


def bank(t, code):
    """Each nesting of split matches one recursive layer of LawForm."""
    u = t
    row = []
    for i in range(t):
        cell, code = split(code)
        sites = []
        for _ in range(t):
            block, cell = split(cell)
            first, strip = split(block)
            a, b = split(first)
            x, y = u+a, u+a+b+1
            sites.extend((x, y))
            u = y+1
            for x, y in cell_code(u, strip, pattern(i)[1:]):
                sites.extend((x, y))
                u = y+1
        row.append(tuple(sites))
    return tuple(row)


def threshold(p):
    return Fraction(p+1, 2*max(1,p))


def score(row, a):
    """Here a is any membership predicate. All cells count single sites."""
    return min(Fraction(sum(bool(a(x)) for x in s), len(s)) for s in row)


def literal(a, steps):
    """Yield the actual dates, bits and scores of the one-bit construction.

    The first comparison supplies the only bit used by the switch.
    Reading the output panel is a separate observation.
    """
    records = {}
    deadline = 0
    for n in range(steps):
        w, c = split(n)
        p, q = split(w)
        t = max(p,q)+1
        offer = bank(t,c)
        reserve = bank(n+1,0)
        deadline = max(deadline, offer[-1][-1])+1
        deadline = max(deadline, reserve[-1][-1])+1
        b = score(offer, a) >= threshold(p)
        pick = b and t > records.get(p,0)
        if pick:
            records[p] = t
        row = offer if pick else reserve
        yield n, deadline, p, t, b, pick, len(row), score(row,a)


def inspect(row, t, n=None):
    """Recheck a witness without trusting any dynamic-programming state."""
    assert len(row) == t and t >= 1
    u = t
    for word, s in zip(plan(t), row, strict=True):
        assert len(s) == 2*len(word)
        for d, x, y in zip(word, s[::2], s[1::2], strict=True):
            assert u <= x < y and (not d or y == x+d)
            assert n is None or y < n
            u = y+1
    return u


def earliest(a, u, d, r):
    """Slow independent test routine returning the earliest finishing pair."""
    for y in range(u+1,len(a)):
        for x in range(u,y):
            if (not d or y-x == d) and a[x]+a[y] >= r:
                return x, y
    return None


class Transitions:
    def __init__(self,a):
        self.a = tuple(int(bool(x)) for x in a)
        self.n = len(a)
        self.on = [j for j,x in enumerate(a) if x]
        self.cache = {}

    def first(self,u,d,r):
        """Earliest completion paying at least r of two possible hits."""
        if u+max(d,1) >= self.n:
            return None
        if not r:
            return u, u+max(d,1)
        j = bisect_left(self.on,u)
        if not d:
            if j+r > len(self.on):
                return None
            if r==2:
                return self.on[j],self.on[j+1]
            return u,max(u+1,self.on[j])
        if r==1:
            k = bisect_left(self.on,u+d)
            if j==len(self.on):
                return None
            x = min(self.on[j],self.on[k]-d if k<len(self.on) else self.n)
            return (x,x+d) if x+d < self.n else None
        if d not in self.cache:
            self.cache[d] = [x for x in self.on if x+d < self.n and self.a[x+d]]
        xs = self.cache[d]
        j = bisect_left(xs,u)
        return (xs[j],xs[j]+d) if j<len(xs) else None

    def place(self,u,word,need):
        """For each requested credit keep the least free position.

        If a pair actually pays more, the surplus may be discarded.
        This makes the state invariant 'at least', with no double counting.
        """
        state = {0:u}
        history = []
        for j,d in enumerate(word):
            remains = 2*(len(word)-j-1)
            parents = {}
            nxt = {}
            for r,start in state.items():
                for h in range(max(0,need-r-remains), min(2,need-r)+1):
                    edge = self.first(start,d,h)
                    if edge is None:
                        continue
                    v = edge[1]+1
                    if v < nxt.get(r+h,self.n+1):
                        nxt[r+h] = v
                        parents[r+h] = (r,edge)
            if not nxt:
                return None
            history.append(parents)
            state = nxt
        assert need in state
        edges = []
        for parents in reversed(history):
            need, edge = parents[need]
            edges.append(edge)
        assert need==0
        return tuple(v for edge in reversed(edges) for v in edge)

    def fit(self,t,p):
        assert t>=1 and p>=0
        row = []
        u = t
        for word in plan(t):
            r = max(1,p)
            need = ((p+1)*len(word)+r-1)//r
            s = self.place(u,word,need)
            if s is None:
                return None
            u = s[-1]+1
            row.append(s)
        row = tuple(row)
        inspect(row,t,self.n)
        assert score(row,self.a.__getitem__) >= threshold(p)
        return row


def fit(bits,t,p):
    return Transitions(bits).fit(t,p)


def brute(a,u,word,target):
    """Tiny instances only. Return the least attainable next free site."""
    if not word:
        return u if target<=0 else None
    d = word[0]
    best = None
    for x in range(u,len(a)):
        for y in range(x+1,len(a)):
            if d and d != y-x:
                continue
            v = brute(a,y+1,word[1:],target-a[x]-a[y])
            if v is not None and (best is None or v<best):
                best = v
    return best


def tests():
    cases = 0
    for i in range(20000):
        assert pair(*split(i)) == i
    for n in range(1,9):
        for a in product((0,1), repeat=n):
            f = Transitions(a)
            for d,u,r in product(range(5),range(n+1),range(3)):
                x = f.first(u,d,r)
                y = earliest(a,u,d,r)
                assert (x is None) == (y is None)
                if x:
                    assert y[1]==x[1] and u<=x[0]<x[1] and a[x[0]]+a[x[1]]>=r
                cases += 1
            for word in [(0,1),(0,2),(1,2),(2,0),(0,1,1)]:
                for need in range(2*len(word)+1):
                    x = f.place(0,word,need)
                    assert (None if x is None else x[-1]+1) == brute(a,0,word,need)
                    cases += 1
    print("PASS",cases,"comparisons to exhaustive endpoint searches")
    rng = Random(332)
    for t in range(1,12):
        for _ in range(16):
            inspect(bank(t,rng.getrandbits(256)),t)
    a = lambda n: n%2==0
    events = list(literal(a,12))
    assert events[0]==(0,6,0,1,True,True,1,Fraction(1,2)), events[0]
    # Directly compared with evaluation of LawSwitch and LawClock in Lean.
    assert [row[:7] for row in events[:7]] == [
        (0,6,0,1,True,True,1), (1,24,0,1,True,False,2),
        (2,51,0,2,True,True,2), (3,104,0,2,True,False,4),
        (4,185,0,1,True,False,5), (5,306,0,2,True,False,6),
        (6,399,1,2,False,False,7)]
    assert bank(1,418)==((1,3,4,5),)
    assert bank(2,851)==((2,3,4,5,6,7,8,9),(10,11,12,13,14,16,17,18,19,20,21,23))
    for i,pair_event in enumerate(events):
        assert pair_event[0]==i
        if i:
            assert pair_event[1] > events[i-1][1]
    print("PASS geometry, literal clock and feedback")
    for step in (1,2,3,4,5):
        d = max(1,(step-2)**2+1)
        values = [i%step==0 for i in range(10000)]
        T = Transitions(values)
        yes = T.fit(d,step)
        assert yes is not None
        if step>1:
            assert T.fit(d,step-1) is None
            assert score(yes,values.__getitem__)==threshold(step)
    # Rare early hits can be deceptive, as can an arbitrarily long absence.
    assert fit([1]*512+[0]*512,4,1) is not None
    assert fit([0]*512+[1]*512,4,1) is not None
    assert fit([0]*512,4,0) is None
    # Sixteen sites at spacing 128 each supply at most one hit per slot.
    assert fit([i%128==0 for i in range(2048)],1,1) is None
    print("PASS periodic optima and adversarial prefixes")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--test",action="store_true")
    p.add_argument("--bits",help="finite prefix, a string of 0s and 1s")
    p.add_argument("--depth",type=int,default=1)
    p.add_argument("--level",type=int,default=2)
    args=p.parse_args()
    if args.test:
        tests()
    elif args.bits:
        if set(args.bits)-set("01") or args.depth<1 or args.level<0:
            p.error("invalid bit word, depth or level")
        row = fit([int(x) for x in args.bits],args.depth,args.level)
        print("Finite observation only.",row if row is not None else "No fit in this prefix.")
    else:
        p.print_help()
