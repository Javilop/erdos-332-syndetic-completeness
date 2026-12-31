"""Does every thick set contain a tuple of a synchronized regular relation?

Use an NFA on r-tuples of digits (least significant digit first). Letter
transitions are tuples of bit masks of successor states. A zero mask is
allowed. Tuple length is that of its largest component, with shorter
components padded by high zeros. Inputs to the criterion are positive.
"""
from collections import deque
from dataclasses import dataclass
from itertools import product
from math import lcm


def image(mask, rel):
    out = 0
    while mask:
        bit = mask & -mask
        out |= rel[bit.bit_length()-1]
        mask ^= bit
    return out


def then(a, b):
    return tuple(image(m, b) for m in a)


def pieces(s):
    w = s
    while w:
        yield w
        w = (w-1) & s


@dataclass
class Automaton:
    base: int
    rank: int
    start: int
    final: int
    rows: dict

    def __post_init__(self):
        if self.base < 2 or self.rank < 1:
            raise ValueError("base or arity")
        alphabet = set(product(range(self.base), repeat=self.rank))
        if self.rows.keys() != alphabet:
            raise ValueError("incomplete digit table")
        self.n = n = len(next(iter(self.rows.values())))
        if n == 0 or any(len(row) != n for row in self.rows.values()):
            raise ValueError("inconsistent state counts")
        for x in [self.start, self.final, *(m for row in self.rows.values() for m in row)]:
            if type(x) is not int or not 0 <= x < (1 << n):
                raise ValueError("bad set of states")

    def accepts(self, values):
        if len(values) != self.rank or min(values) <= 0:
            raise ValueError("positive coordinates only")
        states = self.start
        while any(values):
            digits = tuple(a % self.base for a in values)
            states = image(states, self.rows[digits])
            values = tuple(a // self.base for a in values)
        return bool(states & self.final)


class ConeTest:
    def __init__(self, spec):
        self.spec = a = spec
        self.full = (1 << a.rank)-1
        self.identity = tuple(1 << i for i in range(a.n))
        self.keys = [(s, w) for s in pieces(self.full) for w in pieces(s)]
        self.index = {k: i for i, k in enumerate(self.keys)}
        self.pre, self.period, self.powers = 0, 1, {}
        for s in pieces(self.full):
            mat = self.step(s, 0, 0)
            z, seen, powers = self.identity, {}, []
            while z not in seen:
                seen[z] = len(powers)
                powers.append(z)
                z = then(z, mat)
            first, per = seen[z], len(powers)-seen[z]
            self.powers[s] = powers, first, per
            self.pre = max(self.pre, first)
            self.period = lcm(self.period, per)
        self.letters = [tuple(self.step(s, w, d) for s, w in self.keys)
                        for d in range(a.base)]

    def step(self, s, w, d):
        # Coordinates outside s already ended. Those in w
        # share a prescribed digit. Others are independent.
        row = [0]*self.spec.n
        for letter, rel in self.spec.rows.items():
            if all((t == 0 if not (s >> j & 1) else t == d if w >> j & 1 else True)
                   for j, t in enumerate(letter)):
                for j, successors in enumerate(rel):
                    row[j] |= successors
        return tuple(row)

    def limit(self, s, residue):
        powers, first, per = self.powers[s]
        return powers[first + (residue-first) % per]

    def empty_profile(self):
        return 0, (self.identity,)*len(self.keys)

    def append(self, profile, d):
        length, maps = profile
        return ((length + 1) % self.period,
                tuple(then(a, b) for a, b in zip(maps, self.letters[d])))

    def present(self, profile, residue):
        # Try every ordered partition of the tracks into successive
        # groups of equal scale. Each recursive step ends a nonempty group.
        p, maps = profile

        def walk(mask, s, r):
            before = image(mask, self.limit(s, r))
            for w in pieces(s):
                end = image(before, maps[self.index[s, w]])
                if end and ((w == s and end & self.spec.final)
                            or (w != s and walk(end, s ^ w, -p))):
                    return True
            return False
        return walk(self.spec.start, self.full, residue)

    def obstruction(self):
        # Store a representative digit word per state of the finite
        # profile machine. Test every nonzero final letter, including
        # transitions back into already seen states.
        root = self.empty_profile()
        queue = deque([(root, ())])
        seen, checked = {root}, set()
        while queue:
            s, u = queue.popleft()
            for d in range(self.spec.base):
                p = self.append(s, d)
                word = u+(d,)
                if d and p not in checked:
                    checked.add(p)
                    for r in range(self.period):
                        if not self.present(p, r):
                            m = self.pre+(r-self.pre) % self.period
                            gap = self.pre + len(word)
                            step = gap + (-gap) % self.period
                            v = sum(t*self.spec.base**i for i, t in enumerate(word))
                            return v, m, step
                if p not in seen:
                    queue.append((p, word))
                    seen.add(p)
        return None


def triples(kind):
    """Relations on (x,y,z) with z=x+y. 'cantor' requires
    a common translate of 0,x,z among ternary zero-one words.
    'same' asks x=y. 'opposite' asks x odd and y even.
    """
    if kind not in {"all", "same", "opposite", "cantor", "separated"}:
        raise ValueError("unknown example")
    base = 3 if kind == "cantor" else 2
    state_count = {"all": 2, "same": 2, "opposite": 3, "cantor": 8, "separated": 6}[kind]

    def go(s, x, y, z):
        if kind == "opposite" and s == 2:
            if x != 1 or y != 0:
                return None
            s = 0
        part, carry = divmod(s, 2)
        new, rem = divmod(x+y+carry, base)
        if z != rem:
            return None
        if kind == "same" and x != y:
            return None
        if kind == "cantor":
            # Balanced-ternary digits of the two differences.
            # Consecutive differences cannot have the same nonzero
            # sign at one position. All other digit pairs are possible.
            cx, a = divmod(x+(part & 1)+1, 3)
            cy, b = divmod(y+(part >> 1)+1, 3)
            if a == b and a != 1:
                return None
            return new + 2*cx + 4*cy
        if kind == "separated":
            # All nonzero bits of x precede all nonzero bits of y.
            if x and (y or part != 0):
                return None
            if y:
                part = 2 if part != 0 else 1
            return new + 2*part
        return new

    start = 1 << (2 if kind == "opposite" else 0)
    final = {"cantor": 1+4+16, "separated": 4+16}.get(kind, 1)
    rows = {digits: tuple(0 if (q := go(i, *digits)) is None else 1 << q
                          for i in range(state_count))
            for digits in product(range(base), repeat=3)}
    return Automaton(base, 3, start, final, rows)


if __name__ == "__main__":
    for kind in ("all", "same", "opposite", "separated", "cantor"):
        test = ConeTest(triples(kind))
        obs = test.obstruction()
        print(kind, "sufficient" if obs is None else "fails", obs)
