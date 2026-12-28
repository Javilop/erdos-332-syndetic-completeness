"""Finite checks for SHARP.pdf and SPLIT.pdf. No part of the proof relies on this script."""
from itertools import product


def need(ok):
    if not ok:
        raise ValueError("arithmetic check failed")


def cube(w):
    pts = [0]
    for x in w:
        need(x > pts[-1])
        pts += [x + a for a in pts]
    return pts


def crop(w, k, m):
    pts = cube(w)
    h = len(pts)
    need(h >= 2*k)
    s = pts[-1]
    c = pts[k-1]
    loss, a = max((2*pts[a] + pts[k-1-a], a) for a in range(k))
    b = k - 1 - a
    left = [0,0,k-1,b,0,a,0,0]
    right = [0,0,a,0,b,k-1,0,0]
    W = 2*s+m
    e = cube(w+[W,3*W,9*W])
    retained = [i for i in range(len(e)) if left[i//h] <= i%h < h-right[i//h]]
    need(retained[0] == 0 and retained[-1] == len(e)-1)
    need(max(y-x for x,y in zip(retained,retained[1:])) <= k)
    lower = 6*W+s-c-pts[b]
    upper = 7*W-s+2*pts[a]
    need(upper-lower == m+c+loss)
    diffs = {e[i]-e[j] for i in retained for j in retained}
    need(lower in diffs and min(x for x in diffs if x > lower) == upper)
    return lower, upper


def all_bases(t, m, w=(), s=0):
    if not t:
        yield list(w)
        return
    for extra in {1, (s+m+1)//2, s+m}:
        yield from all_bases(t-1,m,w+(s+extra,),2*s+extra)


def mb(i):
    return int(format(i, "b"), 4)


def split_check():
    # Build the two lists directly from binary strings.
    pairs = sorted((mb(i)+2*mb(j),i,j) for i in range(256) for j in range(256))
    for n, (z,i,j) in enumerate(pairs):
        need(n == z)
        if n:
            _,p,q = pairs[n-1]
            need(i == p+1 or j == q+1)
    # Check every legal mask of length eight for each deletion allowance.
    masks = 0
    f = [mb(i) for i in range(8)]
    for s in range(1,9):
        a = f[s-1]
        for bits in product((False,True),repeat=8):
            ix = [i for i,v in enumerate(bits) if v]
            if max(y-x for x,y in zip([-1]+ix,ix+[8])) > s:
                continue
            errors = [[f[p]-x for p in ix if abs(f[p]-x) <= a] for x in f]
            need(all(errors))
            need(all(min(v)-max(u) <= a for u,v in zip(errors,errors[1:])))
            masks += 1
    # Delete whole boundary segments, without using the span formulas
    # to compute the resulting differences.
    for k,l in product(range(1,9),repeat=2):
        c,d = mb(k-1),2*mb(l-1)
        h = 2
        while h < 2*max(k,l) or mb(h-1) <= c+d:
            h *= 2
        w = h*h
        x,y = [],[]
        for i in range(8*h):
            cell,r = divmod(i,h)
            if d >= c:
                cut_x = cell == 0 and r >= h-k+1
                cut_y = cell == 2 and (r < l-1 or r >= h-l+1)
            else:
                cut_x = (cell == 4 and r < k-1) or (cell == 5 and r >= h-k+1)
                cut_y = cell == 0 and r >= h-l+1
            if not cut_x:
                x.append(i)
            if not cut_y:
                y.append(i)
        for t,s in ((x,k),(y,l)):
            need(t[0] == 0 and t[-1] == 8*h-1)
            need(all(b-a <= s for a,b in zip(t,t[1:])))
        values = [mb(i) for i in x] + [-2*mb(i) for i in y]
        centre = (9 if d >= c else 18)*w
        lo,hi = centre-1-c-d,centre+max(c,d)
        diffs = {a-b for a in values for b in values}
        need(lo in diffs and min(z for z in diffs if z > lo) == hi)
        need(hi-lo == 1+c+d+max(c,d))
    print("SPLIT OK",len(pairs),"bit decompositions,",masks,"legal masks, 64 extremal gaps")


def main():
    split_check()
    need(crop([3,4,17],3,3) == (323,339))
    examples = 0
    for m in (1,2,3):
        for w in all_bases(4,m):
            for k in range(1,9):
                crop(w,k,m)
                examples += 1
    # True worst gaps on the central two-sided zone of small finite lists.
    f = cube([1,3,9,27])
    total = 0
    for bits in product((False,True),repeat=16):
        ix = [i for i,v in enumerate(bits) if v]
        if not ix:
            continue
        k = max(b-a for a,b in zip([-1]+ix,ix+[16]))
        if k > 4:
            continue
        h = 1 << (k-1).bit_length()
        s = f[h-1]
        reach = f[-1]-3*s
        width = 1+3*f[k-1]
        diffs = sorted({f[i]-f[j] for i in ix for j in ix})
        need(diffs[-1] >= reach)
        need(all(b-a <= width for a,b in zip(diffs,diffs[1:]) if 0 <= a < reach))
        total += 1
    print("SHARP OK", examples, "periodic constructions and", total, "finite selections")


if __name__ == "__main__":
    main()
