"""Cross-check the odd example against digit counting and the automaton."""
import json
from itertools import product
from pathlib import Path
from automatic332 import DFA, recurring, optimal_gap


def digits(n):
    word = []
    while n:
        n, d = divmod(n + 2, 4)
        word.append(d - 2)
    return word


def parity(n):
    w = digits(n)
    return (sum(x % 2 for x in w) % 2, sum(x < 0 for x in w) % 2)


def accepts(machine, n):
    state = 0
    for j in reversed(range((n.bit_length() + 1)//2)):
        state = machine.rows[state][(n >> (2*j)) % 4]
    return state in machine.final


def alike(n):
    w = digits(n)
    return -2 not in w and sum(x != 0 for x in w) % 2 == 0


def in_spectrum(n):
    return ((1, 1) in (parity(n), parity(-n)) or alike(n)
            or (n % 2 == 0 and alike(n//2)))


def translated_blocks():
    weights = (1, 2, -1, -2)
    tables = []
    for t in range(1, 8):
        choices = {}
        for flags in product((0, 1), repeat=4):
            w = 4**11*t + 7 + sum(bit*4**(2*i+1)*v
                                  for i, (bit, v) in enumerate(zip(flags, weights), 1))
            assert w > 0 and w % 16 == 7 and abs(w-4**11*t) < 4**11
            key = parity(w), parity(-w)
            assert key not in choices
            choices[key] = w
        assert len(choices) == 16
        tables.append(choices)
    tests = 0
    for h in range(-150, 151):
        a, b = parity(h), parity(-h)
        for hit in (False, True):
            r = next(v for v in product((0,1), repeat=2)
                     if (a == (1-v[0],1-v[1]) if hit else
                         (1-v[0],1-v[1]) not in (a,b)))
            xs = []
            for j, table in enumerate(tables):
                x = 4**(6+14*j)*table[r, (0,0)]
                for z in xs:
                    assert in_spectrum(h+x-z) == hit
                    tests += 1
                xs.append(x)
    print("Translated positive-difference checks:", tests)


def check():
    if not __debug__:
        raise RuntimeError("run without -O")
    raw, = json.loads(Path("odd.json").read_text())
    a = DFA(tuple(map(tuple, raw["rows"])), frozenset(raw["final"]))
    spectrum = recurring(a)
    assert len(spectrum.rows) == 189 and optimal_gap(spectrum) == 5
    assert all(accepts(spectrum, n) == in_spectrum(n) for n in range(1, 65537))
    assert [in_spectrum(j) for j in range(432,438)] == [True]+[False]*4+[True]
    print("Odd input: 7 states, spectrum: 189, gap: 5, 65536 comparisons")
    points = set()
    for k in range(1,11):
        O = {sum(x*4**j for j,x in enumerate(v)) for v in product((0,1), repeat=k)
             if sum(v) % 2}
        points.update(2*4**k+d*u for u in O for d in (1,2))
    assert len(points) == 2046
    assert all(accepts(a,x) for x in points)
    assert all(2*x-y not in points for x in points for y in points if y<x)
    print("No progression among first",len(points),"points")
    vectors = {parity(n)+parity(-n) for n in (1,2,-1,-2)}
    assert len(vectors) == 4 and all(sum(v) == 3 for v in vectors)
    assert not any(in_spectrum(23*(4**(4*j)-1)) for j in range(1,81))
    tests = 0
    for m in range(12,65):
        for c in range(1,16):
            cells = set(range(0,m*m,m)) | set(range(0,m*m,m+1))
            close = {(a,b) for a in cells for b in cells if 1 <= a-b <= 4}
            assert len(close) == 7 and len(set().union(*close)) == 14
            end = {2*m, (m-2)*(m+1), 3*(m+1), (m-2)*m}
            pts = {c*u+(c-1)*(u in end) for u in cells}
            small = {x-y for x in pts for y in pts if 0 < x-y <= 4*c}
            assert small == {c,c+1,4*c-1,4*c}
            tests += 1
    print("Cell sharpness examples:", tests)
    translated_blocks()


if __name__ == "__main__":
    check()
