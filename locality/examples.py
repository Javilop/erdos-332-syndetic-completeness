"""Finite controls for the sample filter and forced exterior pair."""
from itertools import combinations


def dif(f):
    return {abs(y-x) for x,y in combinations(f, 2)}


def run(s, m):
    return any(all(x+j in s for j in range(m)) for x in s)


def digits(x):
    while x:
        x,r = divmod(x,3)
        if r == 2:
            return False
    return True


def endpoints(d):
    a,b,p = 0,0,1
    while d:
        d,r = divmod(d,3)
        if r == 1:
            a += p
        elif r == 2:
            b += p
            d += 1
        p *= 3
    return b,a


def plant(t, lengths):
    entries = set()
    for d in lengths:
        if d in t:
            continue
        x,y = endpoints(d)
        p = 1
        while p <= max(entries,default=0)+max(t,default=0)+y:
            p *= 3
        assert y-x == d and digits(p+x) and digits(p+y)
        entries.update((p+x,p+y))
    assert not dif(entries) & t
    return entries


def main():
    checks = failed = 0
    for m in range(1,6):
        # Exhaust the allowable missing sets on the eight relevant lengths.
        options = [{d+1 for d in range(8) if mask >> d & 1} for mask in range(256)]
        options = [t for t in options if not run(t,m)]
        for mask in range(512):
            f = {i for i in range(9) if mask >> i & 1}
            lengths = dif(f)
            forced = all(lengths-t for t in options)
            assert forced == run(lengths,m)
            checks += 1
            if not forced:
                # A finite prefix of the witness with the separate M-1 omissions.
                t = lengths.union(range(10,10+m-1))
                assert not run(t,m) and (m==1 or run(t,m-1))
                a = plant(t,list(range(1,12))*2)
                assert not dif(a) & lengths
                failed += 1
    for k in range(2,26):
        endpoint = 3**k
        l = (endpoint-1)//2
        f = {0,l,endpoint}
        assert all(map(digits,f)) and run(dif(f),2)
        assert [x for x in dif(f) if not l <= x < 2*l] == [endpoint]
    t = set(range(4,8))
    a = plant(t,list(range(1,15))*4)
    triples = [(x,y) for x,y in combinations([0,4,9],2) if any(z-x >= 0 and z-x+y in a for z in a)]
    assert triples == [(0,9)] and not t & dif(a)
    print("PASS", checks,"sample/width pairs,",failed,"finite witness prefixes, 24 exterior cases and {0,4,9}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    main()
