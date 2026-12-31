"""Erdős 332: exact common window from an integer count specification.

CLI: python counts.py '{[x,y,z]: (x=y and x%6=0) or (x=z and x%6=1)}'
Multiple arguments denote simultaneous recurrence, in the same colour cycle.
Every colour is read once per cycle, starting with the low ternary digit.
All input coordinates are implicitly nonnegative. No external parameters.
Uses islpy. No randomization, numerical tolerances or enumeration cutoff.
"""
import json
import sys
import islpy as isl

DIM = isl.dim_type.set


def names(letter, r):
    return [letter + str(i) for i in range(r)]


def row(xs):
    return "[" + ",".join(xs) + "]"


def relation(src, dst, terms):
    return isl.Map("{ " + row(src) + " -> " + row(dst) + " : "
                   + " and ".join(terms) + " }")


def domain(spec):
    s = isl.Set(spec)
    if (s.dim(isl.dim_type.param) or s.dim(DIM) < 1 or s.get_space().is_wrapping()
            or any(b.is_rational() for b in s.get_basic_sets())):
        raise ValueError("use a flat integer set of dimension >= 1, with no parameters")
    s = s.reset_tuple_id()
    for i in range(s.dim(DIM)):
        s = s.lower_bound_val(DIM, i, 0)
    return s


def universal_depth(image):
    """All x such that (x,n) is in image for every nonnegative n."""
    r = image.dim(DIM)-1
    space = isl.Set.universe(image.get_space()).lower_bound_val(DIM, r, 0)
    return space.subtract(image).project_out(DIM, r, 1).complement().coalesce()


def tail(s):
    """Cofinal differences of the count set, including all boundary effects."""
    r = s.dim(DIM)
    a, b, x = (names(v, r) for v in "abx")
    eqs = [f"{i} - {j} = {k} and {i} >= n and {j} >= n" for i,j,k in zip(a,b,x)]
    image = s.flat_product(s).apply(relation(a+b, x+["n"], eqs+["n >= 0"]))
    return universal_depth(image)


def radius(c):
    """Smallest l-infinity covering radius in the integer grid, or None."""
    r = c.dim(DIM)
    a, x = (names(v, r) for v in "ax")
    eqs = [f"-n <= {i} - {j} <= n" for i,j in zip(a,x)]
    image = c.apply(relation(a, x+["n"], eqs+["n >= 0"]))
    test = isl.Set.universe(image.get_space()).lower_bound_val(DIM, r, 0)
    exceptional = test.subtract(image).project_out(DIM, 0, r)
    good = isl.Set("{ [n] : n >= 0 }").subtract(exceptional)
    return None if good.is_empty() else good.dim_min_val(0).to_python()


def concatenate(x, y):
    """Length, leading misses, trailing misses, and maximum consecutive misses."""
    a,b,c,d = x
    l,p,s,m = y
    return (a+l, b+(p if a==b else 0), s+(c if l==s else 0), max(d,m,c+p))


def insert(part, key, region):
    if not region.is_empty():
        part[key] = region if key not in part else part[key].union(region).coalesce()


def overlay(left, right):
    result = {}
    for u,a in left.items():
        for v,b in right.items():
            insert(result, concatenate(u,v), a.intersect(b))
    return result


def move(part, r, j, add):
    # New region for y evaluates the old function at y+add*e_j.
    x = names("x", r)
    y = x.copy()
    y[j] = f"{x[j]} - ({add})"
    shift = isl.Map("{ " + row(x) + " -> " + row(y) + " }")
    return {key: cell.apply(shift) for key,cell in part.items()}


def adjacent(r, k):
    """All possible consecutive high offsets after k low positions."""
    x,y = names("x",r),names("y",r)
    cases = []
    carry = [0]*r
    for j in range(r):
        loc = (k+j)%r
        step = [(i==loc)-2*carry[i] for i in range(r)]
        eqs = [f"{b} = {a} + ({s}) - 2*t" for a,b,s in zip(x,y,step)]
        cases.append(" and ".join(eqs))
        carry[loc] += 1
    return relation(x,y,["exists t : t>=0 and ((" + ") or (".join(cases) + "))"])


def measure(c):
    """Exact m via symbolic summaries. None is the infinite outcome."""
    r = c.dim(DIM)
    rad = radius(c)
    if rad is None:
        return dict(radius=None,m=None)
    part = {}
    insert(part,(1,0,0,0),c)
    insert(part,(1,1,1,1),c.complement())
    for k in range(r*rad+1):
        if all(n > p for n,p,_,_ in part):
            break
        left,right = (move(part,r,k%r,i) for i in (-1,1))
        part = overlay(overlay(left,part),right)
    else:
        raise ArithmeticError("covering radius certificate failed")
    best = max(item[3] for item in part)
    # Merge regions with equal prefixes or suffixes before checking a boundary.
    left, right = {}, {}
    for (_,p,s,_),cell in part.items():
        insert(left,s,cell)
        insert(right,p,cell)
    edge = adjacent(r,k)
    for s in sorted(left, reverse=True):
        if s+max(right) <= best:
            break
        reachable = left[s].apply(edge)
        for p in sorted(right, reverse=True):
            if s+p <= best:
                break
            if not reachable.is_disjoint(right[p]):
                best = s+p
                break
    return dict(radius=rad,depth=k,cells=len(part),m=1+best)


def compute(*specs):
    if not specs:
        raise ValueError("supply at least one set")
    c = tail(domain(specs[0]))
    for spec in specs[1:]:
        s = domain(spec)
        if s.dim(DIM) != c.dim(DIM):
            raise ValueError("all filters must have the same number of colours")
        c = c.intersect(tail(s)).coalesce()
    return measure(c)


if __name__ == "__main__":
    print(json.dumps(compute(*sys.argv[1:]),sort_keys=True))
