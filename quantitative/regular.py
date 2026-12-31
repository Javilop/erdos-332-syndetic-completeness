"""Compute the gap guarantee for a regular language of finite two-hit samples.

A deterministic complete automaton starts in state 0, reads the characteristic
word from position 0 through the final one, and ignores samples with fewer than
two points. Every accepted sample requires some nonnegative translate giving
two hits. The input A itself need not have an effective description.
"""
from collections import deque


def orbit(start, step):
    order, seen = [], {}
    state = start
    while state not in seen:
        seen[state] = len(order)
        order.append(state)
        state = step(state)
    return order, seen[state]


def classify(zero, one, final):
    """Return one of three cases and the exact least uniform bound, if finite."""
    zero, one, final = tuple(zero), tuple(one), frozenset(final)
    size = len(zero)
    if (size == 0 or len(one) != size or any(type(v) is not int or v < 0 or v >= size
        for row in (zero, one, final) for v in row)):
        raise ValueError("use a complete DFA on states 0 through N-1")
    trans = {}
    for q in range(size):
        states, cycle = orbit(q, zero.__getitem__)
        trans[q] = {one[z] for z in states[cycle:]}
    leading, loop = orbit(0, zero.__getitem__)
    start = frozenset(one[z] for z in leading[loop:])
    layer = set().union(*(trans[x] for x in start))
    if not layer & final:
        todo, visited = deque(layer), set(layer)
        while todo:
            x = todo.popleft()
            if x in final:
                return {"case": "bounded for each input", "uniform": None}
            for y in trans[x] - visited:
                todo.append(y)
                visited.add(y)
        return {"case": "not sufficient", "uniform": None}

    # The first set after the leading one represents distance d = 1.
    subsets, loop = orbit(start, lambda s: frozenset(zero[x] for x in s))
    cover = [any(one[x] in final for x in s) for s in subsets]
    period = len(cover) - loop

    def late_pair(d):
        i = d - 1
        return cover[i if i < loop else loop + (i-loop) % period]

    def tail(b):
        # Check the remaining transient and one full period starting at or above b.
        return all(any(late_pair(d) for d in range(n, n+b))
                   for n in range(b, max(b, loop+1) + period))

    def trapped(n, width):
        # State immediately after the last one and the span from the first.
        seen = [set() for _ in range(n+width)]
        seen[0].update(start)
        for span in range(n+width):
            for q in seen[span]:
                z = q
                for d in range(1, n+width-span):
                    if d >= n:
                        state = one[z]
                        if state in final:
                            return True
                        seen[span+d].add(state)
                    z = zero[z]
        return False

    b = next(k for k in range(1, size+1) if tail(k))
    width = next(k for k in range(b, min(size, 2*b-1)+1)
                 if all(trapped(n, k) for n in range(1, k)))
    return {"case": "uniform", "uniform": width, "pair_threshold": b}
