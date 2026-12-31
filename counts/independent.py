"""Independent small oracles. No islpy, set arithmetic, or recursive word summaries."""
from functools import cache
from itertools import permutations, product


def digits(n,r):
    values = [0]*r
    j = 0
    while n:
        n, b = divmod(n+1,3)
        values[j%r] += b-1
        j += 1
    return tuple(values)


def direct(bits):
    # Enumerate maximal zero runs using the actual hit positions.
    pos = [i for i,x in enumerate(bits) if x]
    if not pos:
        raise ArithmeticError("independent block has no hit")
    return (pos[0],len(bits)-1-pos[-1],
            max([b-a-1 for a,b in zip(pos,pos[1:])]+[0]))


def cyclic_pairs(mod,weights):
    # Read a completely arbitrary integer and its successor synchronously.
    # States store phase, carry and both accumulated group elements.
    states = {(0,1,0,0)}
    stack = list(states)
    while stack:
        i,t,x,y = stack.pop()
        for a in range(-1,2):
            c,b = divmod(a+t+1,3)
            z = ((i+1)%len(weights), c, (x+weights[i]*a)%mod, (y+weights[i]*(b-1))%mod)
            if z not in states:
                states.add(z)
                stack.append(z)
    return {(x,y) for _,t,x,y in states if t==0}


@cache
def cyclic_data(mod,weights):
    # Each residue is available in this low block if the weights generate.
    r = len(weights)
    h = (3**(r*(mod//2))-1)//2
    word = [sum(a*b for a,b in zip(weights,digits(n,r)))%mod for n in range(-h,h+1)]
    if set(word) != set(range(mod)):
        raise ValueError("weights do not generate")
    return word,cyclic_pairs(mod,weights)


def cyclic_gap(mod,weights,good):
    if not good:
        return None
    word, pairs = cyclic_data(mod,weights)
    rows = [direct([(x+a)%mod in good for a in word]) for x in range(mod)]
    return 1+max(max(t[2] for t in rows),max(rows[x][1]+rows[y][0] for x,y in pairs))


# Each of three planes has a distinguished free coordinate. Its tie has
# residue beta[i] on the other two. The free coordinate is not smaller.
def tripod(q):
    beta = (2%q,1%q,0)
    k = q//2
    h = (3**(3*k)-1)//2
    low = [digits(n,3) for n in range(-h,h+1)]

    @cache
    def good(x,y,z):
        w = (x,y,z)
        if (x==y and x%q==0) or (x==z and x%q==0) or (y==z and y%q==0):
            return True
        return any(w[i] <= w[m] <= w[j] and (w[m]-beta[j]+beta[i])%q==0
                   for i,m,j in permutations(range(3)))

    @cache
    def scan(u,v,w):
        return direct([good(u+x,v+y,w+z) for x,y,z in low])

    # In a pair of neighbouring blocks the comparison of two coordinates
    # changes by at most 2*k+3. Keep larger separations only up to residue.
    D = 2*k+3
    gaps = range(D+q+1)
    centers = {t for a in range(q) for b,c in product(gaps,repeat=2)
               for t in permutations((a,a+b,a+b+c))}
    if q==4:
        assert scan(0,9,4)[1] == scan(-4,8,2)[0] == 261
    best = 0
    for u,v,w in centers:
        _,s,m = scan(u,v,w)
        best = max(best,m)
        for t in range(q):
            a,b,c = u-2*t,v-2*t,w-2*t
            for y in ((a+1,b,c),(a-2,b+1,c),(a-2,b-2,c+1)):
                best = max(best,s+scan(*y)[0])
    return best+1


def explicit(r):
    # Check all signs in the proposed lower witness for m, with both
    # exceptional planes retained. Separately exhibit failures at M=1,2.
    L = 3**r
    a = (3**(2*r+1)-1)//2
    start = L*a-(L-1)//2-2
    def occurs(n):
        x,y,z = digits(n,r)[:3]
        return x%6 in (1,5) or (x%6==0 and x in (y,z))
    # Add a common positive prefix of colours 1 and 2, above the run.
    pad = sum(3**(r*j+i) for j in range(5,16) for i in (1,2))
    seq = [occurs(pad+n) for n in range(start-1,start+2*L+5)]
    assert seq == [True]+[False]*(2*L+4)+[True]
    H = 3**(2*r)+3**(2*r+1)+3**(2*r+2)+3**(3*r+2)
    sample = (0,L+10,H+1,H+L+12)
    assert all(not occurs(y-x) for x in sample for y in sample if x<y)
    assert sample[1]-sample[0]+1 == sample[3]-sample[2]
    assert all(sum(digits(x,r)) == sum(map(int,ternary(x))) for x in sample)


def ternary(n):
    w = []
    while n:
        n,a = divmod(n,3)
        assert a in (0,1)
        w.append(a)
    return w

if __name__=="__main__":
    for q in range(1,5):
        print("three faces",q,tripod(q),flush=True)
    for r in range(3,9):
        explicit(r)
        print("explicit witnesses",r,2*3**r+5,flush=True)
