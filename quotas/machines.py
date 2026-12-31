"""Exact finite test for the two readings of Theorem 7 of QUOTAS.

There are n >= 1 states 0,...,n-1. An edge (u, symbol, v) consumes one
symbol. Use integer symbols 0,1 for bits, or 0,...,15 for quartet masks
(first two sites in the high bits). All membership bits off the sample
list are free in the mask reading. No silent transitions.
"""


def closure(n, edges):
    """Boolean transitive closure, using only paths of POSITIVE length."""
    out = [0]*n
    for u,v in edges:
        out[u] |= 1 << v
    for k in range(n):
        for u in range(n):
            if out[u] & (1 << k):
                out[u] |= out[k]
    return out


def forces(n, edges, accepting, start=0, reading="masks"):
    """Whether every accepted input has syndetic recurring differences."""
    edges, accepting = tuple(edges), set(accepting)
    if type(n) is not int or n <= 0 or reading not in ("bits", "masks"):
        raise ValueError("state count or reading")
    def state(x):
        return type(x) is int and 0 <= x < n
    if not state(start) or not all(state(x) for x in accepting):
        raise ValueError("start or accepting state")
    alphabet = 2 if reading == "bits" else 16
    for u,a,v in edges:
        if not (state(u) and state(v) and type(a) is int and 0 <= a < alphabet):
            raise ValueError("edge")
    def bad(a):
        if reading == "bits":
            return a == 0
        return (a & 12) != 12 and (a & 3) != 3
    paths = closure(n, ((u,v) for u,_,v in edges))
    cycles = closure(n, ((u,v) for u,a,v in edges if bad(a)))
    reachable = paths[start] | (1 << start)
    for u in range(n):
        if not (reachable & cycles[u] & (1 << u)):
            continue
        if any((paths[u] & (1 << f)) and (paths[f] & (1 << u)) for f in accepting):
            return False
    return True


def check():
    from itertools import product
    count = 0
    def expect(outcome):
        if not outcome:
            raise AssertionError("automaton check failed")

    def dfs(adj, u, v):
        stack = list(adj[u])
        seen = set()
        while stack:
            w = stack.pop()
            if w == v:
                return True
            if w not in seen:
                stack.extend(adj[w])
                seen.add(w)
        return False

    # Compare against explicit graph reachability in both readings.
    for mask in range(256):
        alledges = list(product(range(2),repeat=3))
        edges = [edge for j,edge in enumerate(alledges) if mask & (1 << j)]
        any_adj = [[v for u,a,v in edges if u == i] for i in range(2)]
        bad_adj = [[v for u,a,v in edges if u == i and a == 0] for i in range(2)]
        for F in ([],[0],[1],[0,1]):
            want = not any((i == 0 or dfs(any_adj,0,i)) and
                           dfs(bad_adj,i,i) and
                           any(dfs(any_adj,i,f) and dfs(any_adj,f,i) for f in F)
                           for i in range(2))
            expect(forces(2, edges, F, reading="bits") == want)
            mapped = [(u,12 if a else 10,v) for u,a,v in edges]
            expect(forces(2,mapped,F) == want)
            count += 2
    for a in range(16):
        s = f"{a:04b}"
        expect(forces(1,[(0,a,0)],[0]) == ("11" in (s[:2],s[2:])))
    # An accepting visit on an excursion off the bad cycle suffices.
    sample = [(0,10,0),(0,12,1),(1,3,0)]
    expect(not forces(2,sample,[1]))
    expect(forces(2,[(0,10,0),(0,12,1),(1,3,1)],[1]))
    expect(forces(2,[(0,3,0),(1,10,1)],[0,1]))
    print("PASS",count,"two-state comparisons, 16 masks and 3 excursion tests")


if __name__ == "__main__":
    check()
