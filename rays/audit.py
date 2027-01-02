"""Exact finite checks for the note. No inference of infinite recurrence by sampling."""
from fractions import Fraction as F
from math import isqrt, ceil
from random import Random


def up(a, b):
    return (a+b-1)//b


def column(c, length, base):
    p, q = c.numerator, c.denominator
    return [base(t)+up(t*t*p, q) for t in range(1, length+1)]


def inspect(A, h, m, base, u, v):
    """Certificate check. Only two separate counts on the input."""
    if h < 1 or m < 1 or u < 0 or not 1 <= (v-u)*m*m <= 4:
        return False
    if not all(base(t) >= t for t in range(1,h*m+1)):
        return False
    loss = [sum(x not in A for x in column(s, h*m, base)) for s in (u,v)]
    return 32*h*(sum(loss)+1) <= m


def finite_window(A, h, x, y, anchored):
    # Literal interval test in the surviving pairs, not the proof by first crossing.
    seen = {b-a for i,(a,b) in enumerate(zip(x,y),1) if i>=h and a in A and b in A}
    assert all(j in seen or j+1 in seen for j in range(h))
    if anchored:
        assert all(j in seen for j in range(1,h))


def stress():
    r = Random(332_0102)
    good = 0
    for _ in range(192):
        h = r.randint(1,14)
        k = r.randint(1,6)
        m = 32*h*k + r.randrange(19)
        gap = r.choice((F(1), F(4), F(r.randrange(20,81),20)))/(m*m)
        u = r.choice((F(0), F(11), F(2)-gap, F(r.randrange(30),r.randrange(3,27))))
        v = u+gap
        # The table can be irregular and need not be increasing.
        bases = [lambda t:t*t, lambda t:t+97*((17*t)%123), lambda t:t**3+1]
        base = r.choice(bases)
        x, y = [column(w,h*m,base) for w in (u,v)]
        A = set(x+y)
        for z in r.sample(sorted(A),k-1):
            A.remove(z)
        if inspect(A,h,m,base,u,v):
            good += 1
            finite_window(A,h,x,y,u.denominator==1 or v.denominator==1)
        assert not inspect(A,h,m,base,u,u)
    # Force exactly the budget, then exceed it.
    h, m = 5, 800
    u, v = F(0), F(1,m*m)
    base = lambda t: 10*t**2
    x, y = [column(w,h*m,base) for w in (u,v)]
    A = set(x+y)
    A.difference_update(x[:4])
    assert inspect(A,h,m,base,u,v)
    A.remove(x[4])
    assert not inspect(A,h,m,base,u,v)
    assert 60 < good <= 192
    print('PASS 192 exact deletion trials, accepted',good,'and exact budget boundary')


def witnesses():
    # alpha = 1+sum 3^(-i!), i>=1. Two rational endpoints enclosing the
    # irrational. The first omitted term after i=4 is 3^(-120).
    q = 3**6
    p = q+3**5+3**4+1
    lo = F(p,q)+F(1,3**24)
    hi = lo+F(2,3**120)
    assert (q,p)==(729,1054)
    h = 6
    for model in ('islands','squares'):
        if model=='islands':
            base = lambda t: (q*t)**3+q*t
            u = F(0)
            m = q
            assert h*m*(hi*q-p)<F(1,2)
            # Obtain both endpoints from the input rule, independently of the columns.
            def marks(alpha,t):
                n = q*t
                e = alpha*n
                return base(t)+ceil(n*abs(e-int(e+F(1,2))))
            high = [marks(hi,t) for t in range(1,h*m+1)]
            # Include the first omitted term to handle the jump in the ceiling at integers.
            lo2=lo+F(1,3**120)
            low = [marks(lo2,t) for t in range(1,h*m+1)]
            v = (lo2*q-p)*q
            assert low == high
            A = set(low) | {base(t) for t in range(1,h*m+1)}
        else:
            base = lambda t:t*t
            u = F(p*p-1)
            lo2=lo+F(1,3**120)
            v = (lo2*q)**2-1
            m = isqrt(int(1/(v-u)))+1
            low = [ceil((lo2*q*t)**2) for t in range(1,h*m+1)]
            high = [ceil((hi*q*t)**2) for t in range(1,h*m+1)]
            assert low == high
            A = set(low) | {(p*t)**2 for t in range(1,h*m+1)}
        assert inspect(A,h,m,base,u,v)
        x,y = [column(w,h*m,base) for w in (u,v)]
        assert set(x+y)==A
        finite_window(A,h,x,y,True)
        print('PASS',model,'q =',q,'h =',h,'m =',m,'sample times =',h*m)


def root3(n):
    l, r = 0, n+1
    while r-l>1:
        m = (r+l)//2
        if m**3 <= n:
            l = m
        else:
            r = m
    return l


def resampling():
    # gamma = 1/2, rational alpha = 1+1/(q sqrt(q) m^2) for this *finite*
    # instance. Compare the original offsets and the time-changed column.
    for h in range(1,7):
        q = (20*h*h)**2
        m = 32*h*(4*h*h+2)
        assert h*h*2 < isqrt(q)
        jumps = 0
        for t in range(1,h*m+1):
            z = root3(t**4)
            assert z**3 <= t**4 < (z+1)**3
            # ceil(z^(3/2)/m^2) by exact integer comparisons.
            y = isqrt(z**3)//(m*m)
            y += int(y*y*m**4 < z**3)
            assert up((t-1)**2,m*m) <= y <= up(t*t,m*m)
            jumps += (y!=up(t*t,m*m))
        assert jumps <= h*h and 32*h*(jumps+1)<=m
    print('PASS time change, gamma = 1/2, six exact integer trials')


def boundary():
    for m in (33,79,128,337,801):
        T = 12*m
        x,y = [column(c,T,lambda t: t*t) for c in (F(5)-F(1,m*m),F(5)+F(1,m*m))]
        seen = {b-a for a,b in zip(x,y)}
        assert {k for k in seen if k%2==0} == {2*j*j for j in range(1,13)}
        assert set(range(1,288,2))<=seen and 4 not in seen
    print('PASS optimal width example at five scales')


def holes():
    # Force a run of eight forbidden absolute values of X^2-2Y^2.
    # Check the local obstruction by exhaustive residue comparisons modulo p.
    primes = [3,5,11,13,19,29,37,43]
    n, step = 0, 1
    for j,p in enumerate(primes):
        assert all(p%d for d in range(2,p))
        assert all((x*x-2*y*y)%p for x in range(p) for y in range(p) if x or y)
        n += step*(((p-j-n)*pow(step,-1,p*p))%(p*p))
        step *= p*p
    assert all((n+j)%(p*p)==p for j,p in enumerate(primes))
    print('PASS eight consecutive norm obstructions starting at',n)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    stress()
    witnesses()
    resampling()
    boundary()
    holes()
