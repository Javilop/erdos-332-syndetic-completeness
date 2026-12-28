"""Finite witnesses for Theorem 1 of MATCH.pdf. Python 3, no dependencies.

For a positive witness the caller must know that the partners are uniformly
recurrent (or that the matched spacings recur with positive upper Banach
density). Failure at one length gives no conclusion at later lengths.
"""
from itertools import product


def need(v):
    if not v:
        raise ValueError("invalid match test")


def x(i):
    return int(format(i, "b"), 4)


def forced(n, good):
    """Does every pair of n-position masks hit a member of good?"""
    need(type(n) is int and n >= 2)
    xs = [x(i) for i in range(n)]
    # Select i on the first side or n+j on the second. Negate v by ~v.
    g = {i: [] for i in range(-2*n, 2*n)}

    def clause(a,b):
        g[~a].append(b)
        g[~b].append(a)

    for offset in (0,n):
        for i in range(n-1):
            clause(offset+i,offset+i+1)
    for i,a in enumerate(xs):
        for j,b in enumerate(xs):
            if a + 2*b in good:
                clause(~i,~(n+j))

    def implication(v):
        seen, stack = {v}, [v]
        while stack:
            for t in g[stack.pop()]:
                if t == ~v:
                    return True
                if t not in seen:
                    seen.add(t)
                    stack.append(t)
        return False

    # A variable and its negation in the same strongly connected component
    # are precisely a contradiction in the formula seeking avoidance.
    return any(implication(v) and implication(~v) for v in range(2*n))


def witness(n, *partners):
    """Pass finite lists of positions occupied in the partners."""
    need(len(partners) > 0)
    common = None
    for p in partners:
        p = list(p)
        need(all(type(i) is int and i >= 0 for i in p))
        d = {i-j for i in p for j in p if i >= j}
        common = d if common is None else common & d
    return forced(n,common)


def direct(n):
    # Independent exhaustive enumeration. Compute cross sums by interlacing
    # bits, rather than evaluating x(i) as in the implication graph.
    masks = [p for p in product((0,1), repeat=n)
             if all(a or b for a,b in zip(p,p[1:]))]
    cells = {}
    for i,j in product(range(n),repeat=2):
        bits = sum(((i>>k & 1)+2*(j>>k & 1)) << (2*k)
                   for k in range(n.bit_length()))
        cells[i,j] = bits
    values = sorted(set(cells.values()))
    need(len(values) == n*n)
    boxes = []
    for right,left in product(masks,repeat=2):
        boxes.append(sum(1 << values.index(v) for (i,j),v in cells.items()
                         if right[i] and left[j]))
    return values,boxes


def main():
    count = 0
    for n in (2,3,4):
        values,boxes = direct(n)
        for mask in range(1 << (n*n)):
            good = {d for k,d in enumerate(values) if mask >> k & 1}
            need(forced(n,good) == all(mask & b for b in boxes))
            count += 1
    print("MATCH exhaustive",count,"sets of allowed cross sums at lengths 2,3,4")
    need(witness(2,[0,1,3],[2,4,5]))
    need(not witness(2,[0,1,3],[2,4]))
    need(witness(3,[0,3,9],[7,13,16]))
    need(not witness(3,[0,3,9],[7,13,19]))
    need(not witness(4,[]))
    for m in (3,5,7,9,15):
        for n in range(2,257):
            good = {k for k in range(0,3*x(n-1)+1,m)}
            if forced(n,good):
                break
        else:
            raise ValueError("no prefix within the search range")
        need(witness(n,range(0,3*x(n-1)+1,m)))
        print("MATCH multiples",m,"first forcing prefix",n)
    print("PASS finite witnesses")


if __name__ == "__main__":
    main()
