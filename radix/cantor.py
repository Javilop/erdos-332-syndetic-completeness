"""Integer Cantor sets. Each mask is (radix, iterable of digits containing 0).
None denotes unbounded width. No enumeration of the prefix product is needed.
"""
from functools import lru_cache
from typing import NamedTuple


class Profile(NamedTuple):
    base: int
    top: int
    c: int
    u: int
    J: bool

    @property
    def C(self): return self.c == 1

    @property
    def U(self): return self.u == 2

    @property
    def V(self): return self.c <= 2


def gap(modulus, D):
    pts = sorted({x % modulus for x in D})
    return max(y-x for x, y in zip(pts, pts[1:] + [modulus]))


@lru_cache(maxsize=512)
def _profile(b, E):
    D = {x-y for x in E for y in E}
    return Profile(b, E[-1], gap(b, D), gap(2*b, D), 1 in D)


def profile(mask):
    b, E = mask
    E = tuple(E)
    if type(b) is not int or b < 2 or not E or 0 not in E or any(
            type(d) is not int or d < 0 or d >= b for d in E):
        raise ValueError('expect an integer base >= 2 and digits in [0,b) including 0')
    return _profile(b, tuple(sorted(set(E))))


class State(NamedTuple):
    P: int = 1
    R: int = 0
    F: int = 1
    G: int = 2


def step(s, f):
    P, R, F, G = s
    return State(P*f.base, R+P*f.top, F if f.C else max(G, f.c*P-2*R),
                 max(G, f.u*P-2*R))


def traverse(prefix):
    s = State()
    for mask in prefix:
        s = step(s, profile(mask))
    return s


def periodic(prefix, period):
    """Least positive width or None. Period starts immediately after prefix."""
    tail = [profile(a) for a in period]
    if not tail:
        raise ValueError('empty period')
    if all(t.C for t in tail) and any(t.J for t in tail):
        return traverse(prefix).F
    if all(t.U for t in tail):
        return traverse(prefix).G
    return None


def paths(masks, edges, start=0):
    """Vertex-labelled finite graph. Return (verdict, maximum common width).

    Width 0 denotes no infinite input. None denotes no finite common width.
    Digits within a label are read from low places to high places.
    """
    t = [profile(a) for a in masks]
    vs = set(range(len(t)))
    if start not in vs or len(edges) != len(vs):
        raise ValueError('bad graph')
    e = [set(row) for row in edges]
    if not all(row <= vs for row in e):
        raise ValueError('bad edge')

    def reach(vertices):
        # Positive-length transitive closure on the induced graph.
        g = {x:e[x] & vertices for x in vertices}
        for z in vertices:
            for x in vertices:
                if z in g[x]:
                    g[x].update(g[z])
        return g

    untrimmed = reach(vs)
    cycles = {v for v in vs if v in untrimmed[v]}
    live = {v for v in untrimmed[start] | {start} if untrimmed[v] & cycles}
    if start not in live:
        return 'empty', 0
    g = reach(live)
    h = reach({x for x in live if not t[x].J})
    no_j = {v for v in h if v in h[v]}
    missing_c = {v for v in live if not t[v].C}
    for v in live:
        if not t[v].U and (v in no_j or any(v in g[w] for w in g[v] & missing_c)):
            return 'some unbounded', None

    # A vertex occurs at unbounded positions iff accessible from a reachable cycle.
    late = set().union(*(g[x] for x in live & cycles))
    for v in late:
        if not t[v].V or (not t[v].U and g[v] & (missing_c | no_j)):
            return 'all finite, no common bound', None

    # All paths now have a safe cut at the number of live vertices.
    # States sharing P,R,F,G and the next vertex can be merged.
    frontier = {(start,State())}
    for _ in range(len(live)):
        frontier = {(w,step(s,t[v])) for v,s in frontier for w in e[v] & live}
    answer = max(s.G if (g[v] | {v}) & (missing_c | no_j) else s.F for v,s in frontier)
    return 'uniform', answer


DECIMAL = [(10, (0,2,4,9)), (10, (0,3,5,9)), (10, (0,1,4,9)), (10, (0,1,2,9))]


if __name__ == '__main__':
    A, B, C, D = DECIMAL
    for a in DECIMAL:
        print(a, profile(a), 'width', periodic([], [a]))
    # A late switch from 2 to 0 ends all touches. Widths grow without a common bound.
    print('2 -> 0', paths([C,A], [[0,1],[1]]))
    E = (10, (0,2,6,9))
    print('2 -> fixed full-width mask', paths([C,(10,(0,1,6,9))], [[0,1],[1]]))
    print('2 <-> E', paths([C,E], [[1],[0]]))
