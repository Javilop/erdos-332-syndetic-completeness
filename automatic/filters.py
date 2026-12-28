"""Finite certificates for FILTERS.pdf. Python 3.11+, no packages or solver.

Each row lists at most five consecutive-pair requirements. Exhausting the
choices of one member of each requirement suffices to force a window hit.
"""
from itertools import product
import json
from pathlib import Path


def need(v):
    if not v:
        raise ValueError("invalid finite certificate")


def x(i):
    return int(format(i, "b"), 4)


def pairs(m):
    # For power-of-two m the period divides the least 2**s with 4**s >= m.
    need(m > 0 and not m & (m-1))
    h = 1
    while h*h < m:
        h *= 2
    cells = set()
    for tag, factor in enumerate((1, -2)):
        v = [tag*m+factor*x(i)%m for i in range(h+1)]
        need(v[0] == v[-1])
        cells.update(tuple(sorted((a,b))) for a,b in zip(v,v[1:]))
    return sorted(cells)


def differences(m, right, left, signed):
    offsets = set(right) | {a+m for a in left}
    return {(a-b)%m for a in offsets for b in offsets if signed or a<m or b>=m}


def verify(m, width, signed, rows):
    edges = pairs(m)
    need(len(rows) == m)
    count = 0
    for z, row in enumerate(rows):
        need(1 <= len(row) <= 5 and all(type(i) == int and 0 <= i < len(edges) for i in row))
        for choice in product(*(edges[i] for i in row)):
            count += 1
            r = [a for a in choice if a < m]
            l = [a-m for a in choice if a >= m]
            need(any((d-z)%m < width for d in differences(m,r,l,signed)))
    print("Cyclic upper",m,width,"ordered" if not signed else "signed",
          len(edges),"edges,",count,"choices")
    return count


def lower(m, z, width, right, left, signed=False):
    a = set(right) | {v+m for v in left}
    need(all(0 <= v < m for v in right+left))
    need(all(u in a or v in a for u,v in pairs(m)))
    d = sorted(differences(m,right,left,signed))
    need(all(i%m not in d for i in range(z,z+width-1)))
    need(max(y-x for x,y in zip(d,d[1:]+[d[0]+m])) == width)
    print("Cyclic lower",m,width,"starts",z,"with",len(d),"residues")


def works(q, residues):
    """Theorem 2 for the positive half-line. Pass the dyadic quotient and S."""
    edges = pairs(q)
    s = {d % q for d in residues}
    variables = {a for pair in edges for a in pair}
    # Unused variables can be set false. The negative literal for a is ~a.
    graph = {lit: set() for a in variables for lit in (a, ~a)}
    for a,b in edges:
        graph[~a].add(b)
        graph[~b].add(a)
    for a in variables:
        if a < q:
            for b in variables:
                if b >= q and (a-b) % q in s:
                    graph[a].add(~b)
                    graph[b].add(~a)

    def forces_opposite(v):
        seen = {v}
        stack = [v]
        while stack:
            for u in graph[stack.pop()]:
                if u == ~v:
                    return True
                if u not in seen:
                    seen.add(u)
                    stack.append(u)
        return False

    # A contradiction means that no admissible masks can avoid S.
    return any(forces_opposite(a) and forces_opposite(~a) for a in variables)


def test_criterion():
    totals = 0
    for q in (1,2,4,8):
        edges = pairs(q)
        cross = set()
        for choice in product(*edges):
            ds = {(a-b) % q for a in choice for b in choice if a < q <= b}
            cross.add(sum(1 << d for d in ds))
        for mask in range(1 << q):
            s = [d for d in range(q) if mask >> d & 1]
            need(works(q,s) == all(ds & mask for ds in cross))
            totals += 1
    print("PASS rotation test against all endpoint choices for",totals,"filters")


def reject_bad_rows(rows):
    for broken in ([], [0]):
        try:
            # At start 1 a single endpoint only gives zero, outside [1,4].
            verify(64,4,False,[rows[0],broken]+rows[2:])
        except ValueError:
            continue
        raise ValueError("missed a corrupted row")
    print("PASS rejected an empty row and an insufficient row")


def main():
    data = json.loads(Path(__file__).with_name("intervals.json").read_text())
    need(len(data)==3)
    test_criterion()
    reject_bad_rows(data[0])
    count = sum(verify(*spec,table) for spec,table in zip(
        [(64,4,False),(128,5,False),(512,4,True)],data))
    lower(128,23,5,[1,5,17,20,64,68,80,84,85],[86,88,96,118,126])
    lower(256,109,6,[1,5,17,21,65,68,80,84,85],[86,94,118,126,128,216,222,246,254])
    need(count == 4678)
    print("PASS 704 windows,",count,"local assignments")


if __name__ == "__main__":
    main()
