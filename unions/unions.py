"""The local criterion for a nonempty repeating block of digit masks.

A level is (base, (mask_i, ...)). Each mask is a set of allowed digits,
including zero. A finite initial segment is immaterial to the yes/no answer.
A cycle of just the comparison signals also suffices, as in MixPeriod.lean.
"""
from itertools import product


def validate(levels):
    if not levels:
        raise ValueError('empty period')
    size = len(levels[0][1])
    for b, masks in levels:
        if type(b) is not int or b < 2 or len(masks) != size:
            raise ValueError('incompatible levels')
        for E in masks:
            if 0 not in E or any(type(a) is not int or not 0 <= a < b for a in E):
                raise ValueError('bad mask')
    return size


def classify(cycle):
    """Return all passing ordered pairs. An empty set is a negative verdict.

    Raise ValueError outside the top-omission hypothesis.
    """
    k = validate(cycle)
    if any(all(b-1 in E[i] for b, E in cycle) for i in range(k)):
        raise ValueError('an index never omits the top digit')
    answer = set()
    for i, j in product(range(k), repeat=2):
        hit = any(any(x != 0 and x in E[j] for x in E[i]) for _, E in cycle)
        full = all(len({(x-y) % b for x in E[i] for y in E[j]}) == b
                   for b, E in cycle)
        if hit and full:
            answer.add((i, j))
    return answer


def octal(bit):
    return 8, ({0, 2, 3} if bit else {0, 1, 3}, {0, 2, 4, 6})


if __name__ == '__main__':
    for w in ([0], [1], [0, 1], [1, 0, 0, 0, 0, 0]):
        print(w, sorted(classify(list(map(octal, w)))))
