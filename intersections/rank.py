"""Exhaustive integer checks for the two-input rank theorem. Python 3.10+."""
from itertools import combinations
from fractions import Fraction


def enumerate_scores(n):
    """Minimum alpha(W)/|W| for each of the 2^(n choose 2) labelled graphs."""
    pairs = list(combinations(range(n), 2))
    edge_bits = [[0] * n for _ in range(n)]
    for bit, (i, j) in enumerate(pairs):
        edge_bits[i][j] = edge_bits[j][i] = 1 << bit
    card = [s.bit_count() for s in range(1 << n)]
    graph_count = 1 << len(pairs)
    scores = []
    for g in range(graph_count):
        neighbors = [sum(1 << j for j in range(n) if edge_bits[i][j] & g)
                     for i in range(n)]
        alpha = [0] * (1 << n)
        a = b = 1
        for w in range(1, 1 << n):
            t = w & (w - 1)
            i = (w ^ t).bit_length() - 1
            r = alpha[w] = max(alpha[t], 1 + alpha[t & ~neighbors[i]])
            if r * b < a * card[w]:
                a, b = r, card[w]
        scores.append(Fraction(a, b))
    return scores


def main():
    # Keep one color on each edge. Deleting any extra edges can only raise a score.
    for n, target, one_third, two_fifths in [
            (2, Fraction(1, 2), 2, 2),
            (3, Fraction(1, 2), 6, 6),
            (4, Fraction(1, 2), 18, 18),
            (5, Fraction(2, 5), 12, 0),
            (6, Fraction(1, 3), 0, 0)]:
        scores = enumerate_scores(n)
        minima = [min(x, y) for x, y in zip(scores, reversed(scores))]
        a = sum(3*x > 1 for x in minima)
        b = sum(5*x > 2 for x in minima)
        if (max(minima), a, b) != (target, one_third, two_fifths):
            raise ValueError((n, max(minima), a, b))
        print(f"PASS K{n} all {len(minima)} labelled red-blue colorings. "
              f"Best minimum {target}, above 1/3: {a}, above 2/5: {b}.")


if __name__ == "__main__":
    main()
