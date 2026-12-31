"""Finite tests from 'How many different blocks suffice?'

A graph is a list of (source, target, emitted_track, reset_mask).
Use -1 for no emission and bit i of the mask to reset track i.
Vertices are nonnegative integers. Time starts at zero.
"""
from collections import defaultdict, deque


def reachable(starts, edges):
    adj = defaultdict(list)
    for u, v, *_ in edges:
        adj[u].append(v)
    seen = set(starts)
    queue = deque(seen)
    while queue:
        for v in adj[queue.popleft()]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    return seen


def components(edges):
    """Edge lists of the strongly connected components containing a cycle."""
    vertices = {v for e in edges for v in e[:2]}
    backward = [(v, u) for u, v, *_ in edges]
    while vertices:
        v = min(vertices)
        c = reachable([v], edges) & reachable([v], backward)
        vertices -= c
        inside = [e for e in edges if e[0] in c and e[1] in c]
        if inside:
            yield inside


def avoiding(edges):
    """Find a recurrent support where every emitted track also resets."""
    todo = list(components(edges))
    while todo:
        c = todo.pop()
        resets = 0
        for e in c:
            resets |= e[3]
        left = [e for e in c if e[2] == -1 or resets & (1 << e[2])]
        if len(left) == len(c):
            return c
        todo.extend(components(left))
    return []


def bad_starts(edges, vertices):
    """Tail starts permitting a walk with every recurrent emitter reset at least once."""
    possible = {(v, 0) for v in vertices}
    queue = deque(sorted(possible))
    adj = defaultdict(list)
    for e in edges:
        adj[e[0]].append(e)
    arcs, allowed = [], []
    while queue:
        a = (u, mask) = queue.popleft()
        for _, v, i, resets in adj[u]:
            b = (v, mask | resets)
            if b not in possible:
                possible.add(b)
                queue.append(b)
            arcs.append((a, b))
            if i == -1 or b[1] & (1 << i):
                allowed.append((a, b))
    cycles = {e[0] for c in components(allowed) for e in c}
    backward = reachable(cycles, [(b, a) for a, b in arcs])
    return {v for v in vertices if (v, 0) in backward}


def classify(edges, start=0):
    """Return (every input succeeds, sharp uniform integer bound or None)."""
    if type(start) is not int or start < 0:
        raise ValueError("Invalid initial vertex")
    edges = list(edges)
    for e in edges:
        if len(e) != 4 or any(type(x) is not int for x in e):
            raise ValueError("Expected integer edge data")
        if min(e[0], e[1], e[3]) < 0 or e[2] < -1:
            raise ValueError("Invalid labels")
    vertices = reachable([start], edges)
    edges = [e for e in edges if e[0] in vertices]
    if avoiding(edges):
        return False, None
    bad = bad_starts(edges, vertices)
    # A bad continuation can be prepended with any legal finite segment.
    front = {start}
    for s in range(len(vertices) + 1):
        if not front & bad:
            return True, 3**s
        front = {v for u, v, *_ in edges if u in front}
    return True, None


if __name__ == "__main__":
    examples = {
        "no reset": [(0, 0, 0, 0)],
        "one late reset": [(0, 0, 0, 0), (0, 1, -1, 1), (1, 1, 0, 0)],
        "bound nine": [(0, 1, -1, 0), (1, 2, 0, 1), (2, 2, 0, 0)],
        "two loops": [(0, 0, 0, 2), (0, 0, 1, 1)],
    }
    for name, graph in examples.items():
        print(name, classify(graph))
