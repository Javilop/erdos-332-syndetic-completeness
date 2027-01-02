#!/usr/bin/env python3
"""Finite checks for the power example and the combinatorics of omissions."""
from fractions import Fraction
from math import ceil, isqrt

def require(test, label):
    if not test:
        raise AssertionError(label)

def rounding():
    count = 0
    for i in range(-48,49):
        x = Fraction(i, 8)
        for j in range(-39,40):
            y = Fraction(j, 7)
            for d in range(-3,4):
                if ceil(x)-ceil(y)!=d:
                    require(abs(x-round(x))<=abs(x-y-d),'rounding bound')
                u=x-(x//1)
                z=x-y-d
                require((ceil(x)-ceil(y)==d)==(ceil(u)==ceil(u-z)),'strip endpoint')
                count+=1
    print('PASS rounding and strip endpoints',count)

def first(x):
    w=x**3
    k=isqrt(w)
    return k+(k*k<w)

def second(m):
    # For y=1/3+m sqrt(2), we have 27 y^3 = a+b sqrt(2).
    a,b=1+54*m*m,9*m+54*m**3
    k=isqrt((a+isqrt(2*b*b))//27)+1
    def high(t):
        v=27*t*t-a
        return v>=0 and v*v>=2*b*b
    require(high(k) and not high(k-1),'surd ceiling')
    return k

def start(X):
    # The first second-grid index in [X,infinity), X a positive integer.
    m=isqrt((3*X-1)**2//18)+1
    require(18*(m-1)**2 < (3*X-1)**2 < 18*m*m,'index')
    return m

def shell(X,limit):
    x=[first(i) for i in range(X//2,3*X+1)]
    y=[second(j) for j in range(start(X),start(2*X))]
    require(min(b-a for f in [x,y] for a,b in zip(f,f[1:]))>2*limit,'spacing')
    cube={n**3 for n in range(10,2*isqrt(3*X)+11,10)}
    missing=sum(u in cube for f in (x,y) for u in f)
    sx=set(x)
    direct=[sum(t+d in sx for t in y) for d in range(-limit,limit+1)]
    data=[0]*(2*limit+1)
    survivors=data.copy()
    i=0
    used=set()
    for t in y:
        while i<len(x) and x[i]<t-limit:
            i+=1
        if i==len(x) or x[i]>t+limit:
            continue
        require(i not in used,'first site repeated across lags')
        used.add(i)
        d=x[i]-t
        data[d+limit]+=1
        if t not in cube and x[i] not in cube:
            survivors[d+limit]+=1
    require(data==direct,'two exact counts')
    require(sum(data)-sum(survivors)<=missing,'charging')
    require(min(survivors)>0,'finite window of lags')
    print('PASS shell',X,'lags',-limit,limit,'range',min(data),max(data),
          'omissions',missing,'minimum surviving count',min(survivors))
    return min(data),max(data),missing,min(survivors)

def rational(X):
    # alpha=7/5 and beta=1/3, hence 15 y = 5+21m
    out={first(i) for i in range(X//2,3*X+1)}
    for j in range((15*X-5+20)//21,(30*X-5+20)//21):
        a,b=(5+21*j)**3,15**3
        k=isqrt(a//b)
        out.add(k+(k*k*b<a))
    distinct=sorted(out)
    gap=min(b-a for a,b in zip(distinct,distinct[1:]))
    require(gap>16,'rational spacing')
    print('PASS rational union on late sample, least positive spacing',gap)

if __name__=='__main__':
    rounding()
    for X in [4096,16384,65536]:
        shell(X,16)
    rational(65536)
