"""Independent finite checks on the cone criterion and on the examples."""
from itertools import product, combinations
from random import Random
from cones import Automaton, ConeTest, triples


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def enumeration(test, v, r, cap):
    # Evaluate by enumerating actual numbers, without any matrix powering.
    a = test.spec
    digits = []
    x = v
    p = test.empty_profile()
    while x:
        x, d = divmod(x, a.base)
        digits.append(d)
        p = test.append(p, d)
    first = test.pre+(r-test.pre) % test.period
    stride = test.pre + len(digits)
    stride += (-stride) % test.period
    length = first+(a.rank-1)*stride
    if sum(first+j*stride for j in range(a.rank)) > cap or length > cap:
        return False
    intervals = [range(v*(a.base**n), (v+1)*(a.base**n))
                 for n in range(first, length+1, stride)]
    # Only use the initial consecutive scales. Any ordered partition
    # already occurs on these. Every tuple uses at most rank scales.
    seen = False
    for indices in product(range(a.rank), repeat=a.rank):
        if set(indices) != set(range(max(indices)+1)):
            continue
        if any(a.accepts(z) for z in product(*(intervals[i] for i in indices))):
            seen = True
            break
    check(seen == test.present(p, r), v, r, a)
    return True


def random_checks():
    rng = Random(3322026)
    count = 0
    for arity in (1, 2, 3):
        for i in range(45):
            n = 1+i % 3
            # Random nondeterministic automata. A tuple is read up
            # through its highest nonzero column.
            a = Automaton(2, arity, 1, rng.randrange(1 << n),
                          {d: tuple(rng.randrange(1 << n) for _ in range(n))
                           for d in product((0, 1), repeat=arity)})
            c = ConeTest(a)
            for v in range(1, 5):
                for residue in range(c.period):
                    count += enumeration(c, v, residue, 10)
            obs = c.obstruction()
            if obs is not None:
                v, m, step = obs
                check(m >= c.pre and step >= c.pre+v.bit_length() and step % c.period == 0)
                enumeration(c, v, m % c.period, 11)
    check(count >= 300, count)
    return count


def template_checks():
    C = [0]
    for j in range(6):
        C += [v+3**j for v in C]
    table = {(b-a, c-b, c-a) for a, b, c in combinations(C, 3)}
    # Differences below 3**6/2 cannot require any digit beyond position five.
    examples = {k: triples(k) for k in ("all", "same", "opposite", "separated", "cantor")}
    for k, a in examples.items():
        obs = ConeTest(a).obstruction()
        check((obs is None) == (k != "same"), k, obs)
    checked = 0
    for x, y in product(range(1, 180), repeat=2):
        target = x+y
        check(examples["all"].accepts((x, y, target)))
        check(examples["same"].accepts((x, y, target)) == (x == y))
        check(examples["opposite"].accepts((x, y, target)) == (x % 2 == 1 and y % 2 == 0))
        check(examples["separated"].accepts((x, y, target)) == (y % (1 << x.bit_length()) == 0))
        check(examples["cantor"].accepts((x, y, target)) == ((x, y, target) in table))
        check(not examples["cantor"].accepts((x, y, target+1)))
        checked += 1
    return checked


def separated_example():
    A = [((10*9**i-2)//8) for i in range(9)]
    holes = {v-u for u, v in combinations(A, 2)}
    check(len(holes) == 36)
    c = triples("cantor")
    tested = 0
    for u, v in product(holes, repeat=2):
        if u+v in holes:
            check(not c.accepts((u, v, u+v)))
            tested += 1
    check(tested == 168, tested)
    return tested


def clauses():
    # The reduction from CNF satisfiability is checked on all
    # subfamilies of the eight 3-literal clauses with distinct variables.
    from controllers import classify
    words = list(product((0, 1), repeat=3))
    for mask in range(256):
        formula = [w for i, w in enumerate(words) if mask >> i & 1]
        if not formula:
            continue
        assignment_exists = any(all(any(x != y for x, y in zip(ass, forbidden))
                                    for forbidden in formula) for ass in words)
        n = len(formula)
        edges = [(0, 0, n, 0), (0, 1, -1, 0)]
        for j in range(3):
            for value in (0, 1):
                resets = sum(1 << i for i, w in enumerate(formula) if w[j] != value)
                edges.append((1+j, 2+j, -1, resets))
        edges.extend((4+i, 4+(i+1) % n, i, 0) for i in range(n))
        check(classify(edges) == (True, None if assignment_exists else 1))
    return 255


if __name__ == "__main__":
    print("Concrete cone comparisons", random_checks())
    print("Three-point tests per example", template_checks())
    print("Excluded ternary triples", separated_example())
    print("CNF comparisons", clauses())
