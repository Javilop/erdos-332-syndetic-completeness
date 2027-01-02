"""Independent exact checks for the 47-window paper. Standard Python 3.10+."""
from fractions import Fraction as F
import importlib.util
from itertools import combinations
import json
from pathlib import Path
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
M = 1_000_000


def check(ok, name):
    if not ok:
        raise AssertionError(name)


def max_gap(m):
    """Enumerate all pairwise collisions at a=1/500. No path data used."""
    best = F(0)
    count = 0
    for i, j in combinations(range(m), 2):
        step = j - i
        den = 500 * step
        for k in range(step):
            num = 500 * k - (i + j) * step
            points = sorted({(step*t*t + num*t) % den for t in range(m)})
            gap = max(y-x for x,y in zip(points,points[1:]+[den+points[0]]))
            count += 1
            if gap*best.denominator > best.numerator*den:
                best = F(gap, den)
    check(count == m*(m*m-1)//6, 'collision count')
    print(f'PASS {m} terms, {count} collision slopes with multiplicity, maximum {best}')
    return best


def check_path(data):
    last = total = 0
    for l,u,path in data:
        if not (l == last < u <= M//2 and path):
            return False
        last = u
        if sum(w for _,w,_ in path) >= 0:
            return False
        for k,(i,w,j) in enumerate(path):
            if not (-23 <= i <= 23 and j == path[(k+1)%len(path)][0]):
                return False
            for b in (F(l,M),F(u,M)):
                for a in (F(1,500),F(1,499)):
                    if a*(j*j-i*i) + b*(j-i) + F(7,8) >= w+1:
                        return False
            total += 1
    return last == M//2 and total == 740 and len(data) == 49


def certificate_checks():
    data = json.loads((ROOT/'cycles.json').read_text())
    check(check_path(data), 'negative cycles')
    data[0][1] -= 1
    check(not check_path(data), 'missed slope negative control')
    data[0][1] += 1
    data[0][2][0][1] += 100
    check(not check_path(data), 'cycle sum negative control')
    with tempfile.TemporaryDirectory() as tmp:
        sp.run([sys.executable,'-IBS',str(ROOT/'circles.py')],cwd=tmp,
               check=True,stdout=sp.PIPE)
        check((Path(tmp)/'cycles.json').read_bytes() == (ROOT/'cycles.json').read_bytes(),
              'regenerate all paths')
    text = sp.check_output([sys.executable,'-IBS',str(ROOT/'mk_cycles.py')])
    check(text == (ROOT/'ReturnUpper.lean').read_bytes(), 'regenerate kernel data')
    print('PASS 49 adjacent slope intervals, 740 integral edges, two negative controls')
    min_slack = F(1)
    for i in range(-23,23):
        center = F(992615+191846*i,M) + F(i*i,500)
        k = round(center)
        for a in (F(1,500),F(1,499)):
            for b in (F(191836,M),F(191856,M)):
                for x in (F(992605,M),F(992625,M)):
                    min_slack = min(min_slack,F(7,16)-abs(x+b*i+a*i*i-k))
    check(min_slack > 0, '46 omissions, all eight corners, fixed nearest integer')
    check(191841*849761 == 163019*M+1, 'slope inverse')
    print('PASS 46 omissions on a box, margin at least', min_slack)
    lo, hi = max_gap(46), max_gap(47)
    check((lo,hi) == (F(211,1625),F(99,850)), 'independent extrema')
    loss = 2*23**2*(F(1,499)-F(1,500))
    check(hi+loss < F(1,8) < lo-loss, 'uniform perturbation')
    print('PASS collision method at both widths with conservative perturbation',loss)


def cuts():
    # Exhaust every ordered pair of nonempty subsets of one isolated triple.
    # Run the old merge algorithm rather than the new two-channel formula.
    target = ROOT.parent/'interlock'/'audit.py'
    spec = importlib.util.spec_from_file_location('joins',target)
    joins = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(joins)
    count = 0
    for h in range(7):
        for budget in range(1,9):
            r = 3*h+budget+1
            for offset in range(-r-h-2,r+h+3):
                points = sorted({0,h,offset})
                lists = joins.samples(points)
                possible = any(x[0] <= y[-1]+r and y[0]+r < x[-1]
                               and joins.greedy(x,y,budget)
                               for x in lists for y in lists)
                cut = (r < offset <= r+h) or (0 <= offset+r < h)
                check(possible == (budget >= h and cut), (h,budget,offset))
                count += 1
    print('PASS',count,'independent finite checks of both orientations and the budget')


if __name__ == '__main__':
    certificate_checks()
    cuts()
