"""Exact finite checks for the overlap criterion. Standard library only."""
from fractions import Fraction as Q
from math import gcd
from random import Random


def psd(A):
    """Integer Schur complements. Scaling by a positive integer is harmless."""
    assert all(len(r) == len(A) for r in A) and all(type(a) is int for r in A for a in r)
    assert all(A[i][j] == A[j][i] for i in range(len(A)) for j in range(i))
    while A:
        a, *r = A[0]
        if a < 0 or (a == 0 and any(r)):
            return False
        if not a:
            A = [t[1:] for t in A[1:]]
            continue
        B = [[a*x-u*v for x,v in zip(t[1:],r)] for u,t in zip(r,A[1:])]
        d = gcd(*(a for t in B for a in t))
        A = B if d <= 1 else [[x//d for x in t] for t in B]
    return True


def squares(F,k):
    bins = {}
    for a in F:
        for i in range(k):
            bins[a+i] = bins.get(a+i,0)+1
    return sum(z*z for z in bins.values())


def differences(F,h):
    return [len(F & {a+d for a in F}) for d in range(h)]


def certificate(h,F,scale,t,P,b):
    # All K entries are multiplied by scale. The displayed budget b is unscaled.
    assert min(F, default=h) >= h and len(P) == h and scale > 0 and t > 0
    assert scale % 1 == 0 and t % 1 == 0
    c = differences(F,h)
    assert c[0] == len(F)
    K = [[c[abs(j-i)] if i!=j else t for j in range(h)] for i in range(h)]
    for k in range(1,h+1):
        mass = squares(F,k)+k*(t-len(F))
        assert mass == sum(sum(row[:k]) for row in K[:k])
        if mass < scale*k*k:
            return False
    if sum(P[i][i] for i in range(h)) > scale*h*b:
        return False
    return psd(P) and psd([[P[i][j]-K[i][j] for j in range(h)] for i in range(h)])


def isolated(c):
    F=set()
    h=len(c)
    end=h
    for d in range(1,h):
        for _ in range(c[d]):
            a=end+h
            F.update((a,a+d))
            end=a+d
    assert differences(F,h)[1:]==c[1:]
    return F


def islands():
    # The actual sites of B on p. 9 of RAYS. No truncation of the powers of two.
    h=12
    F=set()
    indices=[]
    for d in range(1,h):
        n=(2**(d-1))
        while n<=h:
            n+=2**d
        j=(n & -n).bit_length()
        assert j==d
        a=3*2**(n-1)
        F.update((a,a+j))
        indices.append(n)
    P=[[1]*h for _ in range(h)]
    assert certificate(h,F,1,1,P,1)
    assert differences(F,h)[1:]==[1]*(h-1)
    assert not certificate(h,F,1,1,P,Q(999,1000))
    assert not certificate(h,F-{max(F)},1,1,P,1)
    print("PASS RAYS failure example, height",h,"marks",len(F),"max index",max(indices))


def sharp():
    for n in range(1,13):
        b=Q(2*n-1,n)
        for h in (2*n, 2*n+1, 4*n+3):
            c=[(2*n-1 if d%2 else n*int(d%(2*n)==0)) for d in range(h)]
            F=isolated(c)
            P=[[n + n*int((i-j)%(2*n)==0)-int((i-j)%2==0)
                for j in range(h)] for i in range(h)]
            assert certificate(h,F,n,n,P,b)
            assert all(c[j-i]==0 for i in range(0,2*n,2) for j in range(i+2,2*n,2))
            assert not certificate(h,F,n,n,P,b-Q(1,1000))
    h=33
    F=isolated([2*(j%2) for j in range(h)])
    P=[[1+int(i==j) for j in range(h)] for i in range(h)]
    assert certificate(h,F,1,1,P,2)
    assert not certificate(h,F,1,1,P,Q(199,100))
    assert not psd([[0,1],[1,1]]) and not psd([[1,2],[2,1]])
    print("PASS 36 sharp finite profiles and the odd profile at cost two")

def cyclic_mass(c):
    # For multiples of the period and any residual run, only the residual
    # run contributes to the centered sum.
    m=len(c)
    assert all(c[j]==c[-j] for j in range(m))
    a,r=c[0],0
    values=[]
    for k in range(1,m+1):
        r+=a
        values.append(r)
        a+=2*c[k%m]
    return values


def weights(q):
    m=2*q
    # Ramanujan sums by subtracting lower orders.
    table={}
    for r in range(1,m+1):
        if m%r==0:
            table[r]=[r*int(j%r==0)-sum(t[j] for d,t in table.items() if r%d==0)
                      for j in range(m)]
    w=table[m]
    for e in range(2001):
        c=[2*w[0]+w[d]-w[(2*d)%m] for d in range(m)]
        scale=2*w[0]
        if all(a>=scale*k*k for k,a in enumerate(cyclic_mass(c),1)):
            assert sum(c)==m*scale
            assert c[q]==0 and all(c[d]>0 for d in range(m) if d!=q)
            return e,c,w
        w=[2*w[d]+w[d-1]+w[(d+1)%m] for d in range(m)]
    raise AssertionError(q)


def edge():
    for q in range(2,41):
        e,c,w=weights(q)
        if q<=8:
            m=len(c)
            P=[[c[0]+w[(i-j)%m] for j in range(m)] for i in range(m)]
            assert psd(P)
            assert psd([[P[i][j]-c[(i-j)%m] for j in range(m)] for i in range(m)])
    print("PASS exact rational boundary profiles for q = 2 through 40")
    # Concentrate the weights further at the first frequencies.
    q=60
    _,_,w=weights(q)
    m=2*q
    for _ in range(m*m//3):
        w=[2*w[d]+w[d-1]+w[(d+1)%m] for d in range(m)]
    c=[2*w[0]+w[d]-w[(2*d)%m] for d in range(m)]
    scale=c[0]
    assert all(a>=scale*k*k for k,a in enumerate(cyclic_mass(c),1))
    holes=range(q-2,q+3)
    loss=sum(c[d] for d in holes)
    for d in holes:
        c[d]=0
    c[0]+=loss
    assert all(a>=scale*k*k for k,a in enumerate(cyclic_mass(c),1))
    assert 20*loss<scale
    print("PASS period 120, five consecutive missing residues, budget below 8/5")


def density():
    rng=Random(1701)
    for trial in range(50):
        h=rng.randrange(2,15)
        L=rng.randrange(20,70)
        card=rng.randrange((h+L+1)//2,L+1)
        F={h+i for i in rng.sample(range(L),card)}
        c=differences(F,h)
        # Compare with the raw Gram matrix. All windows have enough mass.
        K=[[c[abs(i-j)] for j in range(h)] for i in range(h)]
        assert psd(K)
        for k in range(1,h+1):
            e=squares(F,k)
            assert (L+k-1)*e >= k*k*card*card
            assert 2*e >= k*k*card
    print("PASS 50 positive-density finite checks")


def grid():
    # Integer test with fixed diagonal h. Keep no precomputed eigenspectrum.
    for h in range(1,21):
        c=[(2*h if d%2 else 0) for d in range(h)]
        F=isolated(c)
        assert len(F)<=6*h*h
        P=[[h*(1+int(i==j)) for j in range(h)] for i in range(h)]
        assert certificate(h,F,h,h,P,2)
        assert not certificate(h,F,h,h,P,Q(1999,1000))
        c=[h]*h
        F=isolated(c)
        assert len(F)<=6*h*h
        assert certificate(h,F,h,h,[[h]*h for _ in range(h)],1)
    print("PASS 40 fixed-diagonal bounded samples with independent Gram checks")


def cycle():
    # Compute actual same-period and cross-period differences from the stripes.
    # Check the elementary 129-colour factorization separately, in integer units.
    def parts(i):
        u={129:2,i:1,(i+64)%129:-1,(i+65)%129:-1}
        v={i:1,(i+64)%129:1,(i+65)%129:1}
        return u,v
    def dot(u,v):
        return sum(a*v.get(i,0) for i,a in u.items())
    pairs=[parts(i) for i in range(129)]
    for i,(u,v) in enumerate(pairs):
        assert dot(u,u)==7
        for j,(p,q) in enumerate(pairs):
            k=int((j-i)%129 not in (64,65))
            assert dot(u,p)-dot(v,q)==4*k
    for N in (1,2,3,7,11):
        m=129*N
        allowed={(i-j)%m for i in range(64*N) for j in range(64*N)}
        profile=[sum((t+d)//N%129 not in (64,65) for t in range(N)) for d in range(m)]
        assert set(range(m))-allowed==set(range(64*N,65*N+1))
        assert {d for d,c in enumerate(profile) if c}==allowed
        a=N
        prefix=0
        for k in range(1,2*m+1):
            if k>1:
                prefix+=profile[(k-1)%m]
                a+=N+2*prefix
            assert 8*a>=7*N*k*k
    print("PASS 16641 Gram entries and five stripe periods, exact holes and square sums")


def bad():
    allowed={0}
    for r in range(11):
        allowed.add(2**r)
        allowed.update(j for j in range(2**r,2**(r+1)) if j%2==r%2)
    assert all(x in allowed or x+1 in allowed for x in range(2047))
    for r in range(4,11):
        bad=[j for j in range(2**r+1,2**(r+1)) if j%2!=r%2]
        assert len(bad) >= 2**(r-1)-1 and not (set(bad)&allowed)
    print("PASS width-two obstruction, alternating parity runs through 2047")


if __name__=="__main__":
    assert __debug__
    islands()
    sharp()
    edge()
    density()
    grid()
    cycle()
    bad()
