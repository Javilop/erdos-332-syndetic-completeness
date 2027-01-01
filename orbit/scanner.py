"""Exact optimum for ONE finite factor dictionary, using just graph walks.

One binary word per argument. Outputs inf for no marked cycle. The default
certificate at a single scale does not license a conclusion at larger scales.
"""
import argparse
from collections import deque
from itertools import product
from math import inf


def graph(words):
    """Two possible successors per word, even for one-letter dictionaries."""
    if words and (len({len(w) for w in words}) != 1 or
                  any(not w or set(w) - {'0', '1'} for w in words)):
        raise ValueError("use nonempty binary words of a common length")
    return {w: [w[1:]+b for b in '01' if w[1:]+b in words] for w in words}


def components(adj):
    """Iterative two-pass SCC decomposition, including isolated vertices."""
    rev = {v: [] for v in adj}
    for v in adj:
        for w in adj[v]:
            rev[w].append(v)
    seen, order = set(), []
    for v in sorted(adj):
        todo = [(v, False)]
        while todo:
            u, done = todo.pop()
            if done:
                order.append(u)
            elif u not in seen:
                seen.add(u)
                todo.append((u, True))
                todo.extend((x, False) for x in adj[u] if x not in seen)
    while order:
        v = order.pop()
        if v not in seen:
            continue
        block, todo = set(), [v]
        while todo:
            x = todo.pop()
            if x in seen:
                seen.remove(x)
                block.add(x)
                todo.extend(rev[x])
        yield block


def anchor_period(adj, block, start):
    """Length of a shortest positive loop through a specified vertex."""
    queue = deque([(start, 0)])
    seen = {start}
    while queue:
        v, n = queue.popleft()
        for w in adj[v]:
            if w == start:
                return n+1
            if w in block and w not in seen:
                seen.add(w)
                queue.append((w, n+1))
    return None


def cost(adj, block):
    marks = {v for v in block if v[0] == '1'}
    if not marks:
        return inf
    p = anchor_period(adj, block, min(marks))
    if p is None:
        return inf
    # Reachable lengths repeat modulo p from B=2*q*p onward.
    # A multiple of p is always a hit. Scan the last possible start
    # below B+p, including its whole wait for the next hit.
    step = {x: [v for v in adj[x] if v in block] for x in block}
    active = marks
    last, width = 0, 0
    for d in range(1, 2*len(block)*p + 2*p + 1):
        active = {v for u in active for v in step[u]}
        if not active.isdisjoint(marks):
            width = max(width, d-last)
            last = d
            if width == p:  # loop_width: cannot get worse
                break
        if active == marks:  # exact return of the entire starting state
            break
    return width


def score(words):
    """Minimum width among all legal periodic words of all periods."""
    adj = graph(set(words))
    return min((cost(adj, c) for c in components(adj)), default=inf)


def words_of_size(size):
    return [''.join(row) for row in product("01", repeat=size)]


def circular_score(row):
    # Independent exhaustive circular test. Starting after any hit, count
    # steps to the next hit, including wraparound.
    p = len(row)
    marks = [i for i, b in enumerate(row) if b == '1']
    hits = sorted({(x-y) % p for x in marks for y in marks})
    if not hits:
        return inf
    return max(b-a for a, b in zip(hits, hits[1:]+[p]))


def language(row, size):
    text = row * (1+(size-1+len(row)-1)//len(row))
    return {text[i:i+size] for i in range(len(row))}


def small_crosscheck():
    # Enumerate circles, not graph paths. Update a dictionary with the
    # cost of its best subdictionary via the Boolean lattice.
    best = {k: [inf] * (1 << (1 << k)) for k in (1, 2, 3)}
    for p in range(1, 16):
        for row in words_of_size(p):
            gap = circular_score(row)
            for k, table in best.items():
                mask = sum(1 << int(w, 2) for w in language(row, k))
                table[mask] = min(table[mask], gap)
    total = 0
    for k, table in best.items():
        labels = words_of_size(k)
        for i in range(len(labels)):
            for mask in range(len(table)):
                if mask >> i & 1:
                    table[mask] = min(table[mask], table[mask ^ (1 << i)])
        for mask, value in enumerate(table):
            inputs = {w for i, w in enumerate(labels) if mask >> i & 1}
            got = score(inputs)
            assert got == value, (inputs, got, value)
            total += 1
    print("PASS", total, "full dictionaries vs", 2**16-2, "nonempty circles through period 15")


def worked_example():
    dictionary = language('001010011', 4)
    assert dictionary == set('0010 0011 0100 0101 0110 1001 1010 1100'.split())
    assert score(dictionary) == 1
    table = []
    for p in range(1, 10):
        good = [w for w in words_of_size(p) if language(w, 4) <= dictionary]
        table.append((len(good), min(map(circular_score, good), default=inf)))
    assert table == [(0, inf), (2, 2), (3, 3), (6, 2), (5, 2),
                     (5, 2), (14, 2), (14, 2), (21, 1)]
    print("PASS four-bit dictionary requires period 9 on 8 vertices")


def colours(s):
    """Independent finite examples of the all-shift lemma on page 4."""
    g = s*s
    rows = [[r]*(16*g) for r in range(s)]
    for i in range(s):
        for r, row in enumerate(rows):
            row[i] = row[6*g+s*i] = i
            for j in range(s):
                row[3*g+s*i+j] = i if not r else j
    return sum(rows, [])


def self_test():
    small_crosscheck()
    worked_example()
    for s in range(1, 5):
        c = colours(s)
        for r in range(1, len(c)):
            assert len(set(zip(c, c[r:]+c[:r]))) == s*s
    print("PASS all nonzero rotations for 1 to 4 colours")
    assert score(["000", "001", "010", "100"]) == 3
    assert score(["000", "001", "011"]) == inf
    assert score(["000", "001", "011", "111"]) == 1
    assert score(["0"]) == inf
    assert score(["1"]) == 1
    for n in range(1, 13):
        pairs = [w for w in words_of_size(n) if w.count('1') <= 2]
        assert score(pairs) == 1
        assert score([w for w in pairs if w.count('1') < 2]) == n
    print("PASS isolated pairs, separated single marks, transient marks and one-letter tests")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--test', action='store_true')
    parser.add_argument('words', nargs='*')
    args = parser.parse_args()
    if args.test:
        if not __debug__:
            raise RuntimeError('checks require Python without optimization')
        self_test()
    else:
        print(score(args.words))
