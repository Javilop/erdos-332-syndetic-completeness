"""Finite exact-arithmetic checks for Sections 5 and 6. Use python3 -B."""
from fractions import Fraction
from itertools import combinations
from math import ceil, floor, lcm


def check(condition):
    if not condition:
        raise ArithmeticError('failed finite check')


def norm(x):
    return abs(x-round(x))


def v(n):
    return (n & -n).bit_length()-1


def multipliers():
    # Verify the radius argument, including its non-strict lower endpoint.
    cases = 0
    for a, b in [(1, 11), (1, 4), (1, 3), (2, 5), (4, 9), (49, 100)]:
        lam = Fraction(a, b)
        Q = floor(1/(Fraction(1, 2)-lam))+1
        L = lcm(*range(1, Q+1))
        M = floor(4*lam*L)+Q
        for den in [19, 23, 29, 30, 31, 43, 51, 59, 101, 103, 127]:
            size = ceil(den*lam)
            for u in range(den):
                x = Fraction(u, den)
                if any((n+u) % den < size for n in range(size)):
                    check(norm(x) < lam)
                if norm(L*x) < Fraction(1, 4):
                    continue
                q = min(range(1, Q+1), key=lambda j: norm(j*x))
                z = norm(q*x)
                check(Fraction(q, 4*L) <= z <= Fraction(1, Q) < Fraction(1, 2)-lam)
                m = (floor(lam/z)+1)*q
                check(m <= M and norm(m*x) > lam)
                cases += 1
    return cases


def differences(xs, m):
    return {(a-b) % m for a in xs for b in xs}


def half_periods():
    cases = 0
    for m in range(1, 16):
        for P in combinations(range(m), (m+1)//2):
            missing = set(range(m))-differences(P, m)
            # If present, missing residues must have one valuation < v(m).
            check(len({v(a) for a in missing}) <= 1 and all(v(a) < v(m) for a in missing))
            cases += 1
    for j in range(9):
        m = 2 << j
        check(set(range(m))-differences(range(1 << j), m) == {1 << j})
    return cases


def two_partner_bound():
    # The two periodic witnesses for floor(floor(1/delta)/delta).
    cases = 0
    for den in range(2, 41):
        for num in range(1, den//2+1):
            delta = Fraction(num, den)
            k = floor(1/delta)
            m = floor(k/delta)
            check(k*k <= m and Fraction(k, m) >= delta)
            check(differences(range(k), m) & differences(range(0, k*k, k), m) == {0})
            cases += 1
    return cases


def half_windows():
    # Compare valuation deletion and the window rule on all short supports.
    cases = 0
    for n in range(1, 11):
        for u in range(1 << n):
            vals = {v(i+1) for i in range(n) if (u >> i) & 1}
            for h in range(5):
                check((len(vals) > h) == all(vals.difference(J) for J in combinations(range(5), h)))
                cases += 1
    return cases


if __name__ == '__main__':
    print('rational multipliers above the cutoff', multipliers())
    print('half-density periodic supports', half_periods())
    print('pairs of periodic witnesses', two_partner_bound())
    print('half-density window deletions', half_windows())
    print('All checks passed.')
