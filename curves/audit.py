#!/usr/bin/env python3
"""Independent finite regression tests for Curves.lean, using exact arithmetic."""
from fractions import Fraction as Q
from math import ceil, floor, gcd, isqrt

def require(test, label):
    if not test:
        raise AssertionError(label)

def rotate(r, alpha, u):
    p, q = r.numerator, r.denominator
    require(abs(alpha-r)*q*q < 1 and q > 1, 'approximation')
    a = floor(q*u)
    j = (-a*pow(p, -1, q)) % q
    k = (a+j*p)//q
    require(0 <= j < q and abs(k-u-j*alpha)*q < 2, 'net')
    return j, k

def nets():
    count = 0
    for q in range(2, 67):
        for p in range(1, q):
            if gcd(p, q) != 1:
                continue
            r = Q(p, q)
            for u in (-Q(7, 5),Q(1, 13),Q(-2*q+1,q),Q(39, 2)):
                for direction in [-1,0,1]:
                    rotate(r, r+Q(direction*100,101*q*q), u)
                    count += 1
    print('PASS reduced rational grids, shifted both ways',count)

def fits():
    count = 0
    for B in [1,2,4,7]:
        for z in range(-19,20):
            d = z+B-Q(1,2)
            H = 8*(abs(d)+1)
            for pbase in (1,3,7):
                q = int(32*H)+pbase
                v = Q(q,32)
                r = Q(pbase*q-1,q)
                alpha = r+Q(1 if z%2==0 else -1, 2*q*q)
                t = Q(999983,7)+Q(1,3*q)
                def f(s):
                    return v*s+v/H*abs(s-t-Q(1,3))
                j,k = rotate(r, alpha, t+d/v)
                y = t+j*alpha
                require(t-1 <= k <= t+q*alpha+1, 'domain')
                require(H*abs(f(k)-f(y)-v*(k-y)) <= v*abs(k-y),'secant')
                for a in range(ceil(f(k)),floor(f(k)+B)+1):
                    for b in range(ceil(f(y)),floor(f(y)+B)+1):
                        require(z<=a-b<z+2*B,'window')
                        count += 1
    print('PASS both signs, bent fits and independent choices',count)

def ceil_sqrt_fraction(n,d=1):
    h = isqrt(n//d)
    return h+int(h*h*d<n)

def surd(m):
    # t = m sqrt(2) + 1/3, and 27 t^3 = a + b sqrt(2).
    a,b = 1+54*m*m,9*m+54*m**3
    def above(k):
        x = 27*k*k-a
        return x>=0 and x*x >= 2*b*b
    # floor(27 t^3) fixes floor(t^(3/2)).
    k = isqrt((a+isqrt(2*b*b))//27)+1
    require(above(k) and not above(k-1),'surd ceiling')
    return k

def power_example():
    # Keep only time coordinates in [T,2T]. Test reported lags on this sample.
    T=2**15
    a = {ceil_sqrt_fraction(n**3) for n in range(T,2*T+1)}
    b = {surd(m) for m in range(1,2*T) if (3*T-1)**2 <= 18*m*m <= (6*T-1)**2}
    h = {ceil_sqrt_fraction((21*m+5)**3,15**3)
         for m in range(1,2*T) if 15*T <= 21*m+5 <= 30*T}
    def short(points):
        order=sorted(points)
        return {y-x for x,y in zip(order,order[1:]) if y-x<=64}
    # Each branch separately has spacing over 64, so these adjacent gaps
    # contain all nonzero differences of size at most 64 here.
    require(all(not short(s) for s in (a,b,h)), 'branch spacing')
    irr, rat = short(a|b),short(a|h)
    require(not (rat & set(range(1,17))), 'rational slope control')
    require(all(d in irr or d+1 in irr for d in range(1,64)), 'irrational slope sample')
    require(short({3*x for x in a|b}) == {3*d for d in irr if 3*d<=64},
            'scaled sample')
    print('PASS finite powers 3/2 at phase 1/3 on [32768,65536], distinct short lags',
          len(irr),len(rat))

def semicircles():
    count = 0
    for B in (1,2,3,5):
        h = B*10
        for a in range(2*h):
            for b in range(2*h):
                require(any(((-a-u)%(2*h)<=h and (-b-u)%(2*h)<=h)
                            for u in (-a,-b)), 'closed semicircle')
                count += 1
    print('PASS closed semicircles including antipodal endpoints',count)

if __name__ == '__main__':
    nets()
    fits()
    power_example()
    semicircles()
