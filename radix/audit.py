"""Independent finite checks for the two-circle criterion. Only the standard library."""
from itertools import product
from collections import Counter
import importlib.util
from pathlib import Path


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


HERE = Path(__file__).resolve().parent
models = load('models', HERE.parent/'orbit'/'scanner.py')
cc = load('two_circles', HERE/'cantor.py')


def masks(b):
    for i in range(1,1<<b,2):
        yield tuple(j for j in range(b) if i>>j & 1)

def letters(b, E):
    D = {x-y for x in E for y in E if x>=y}
    return (len({x % b for x in D} | {(-x) % b for x in D}) == b,
            all(r in D or r+1 in D for r in range(b)),
            1 in D)

def cost(p,S):
    R = sorted({(x-y)%p for x in S for y in S})
    return max(b-a for a,b in zip(R,R[1:]+[p]))

def extend(p,S,b,E):
    return p*b,tuple(x+p*y for y in E for x in S)

def check():
    count = 0
    for p in range(1,8):
        for S in masks(p):
            F,G = cost(p,S),cost(2*p,S)
            assert F<=G
            for b in range(2,9):
                for E in masks(b):
                    C,U,_ = letters(b,E)
                    q,T=extend(p,S,b,E)
                    f,g=cost(q,T),cost(2*q,T)
                    assert (f==F if C else f>=G), (p,S,b,E,F,G,f,g)
                    assert (g==G if U else g>p and g>=G), (p,S,b,E,F,G,f,g)
                    state = cc.step(cc.State(p,max(S),F,G), cc.profile((b,E)))
                    assert state==(q,max(T),f,g), (p,S,b,E,state)
                    count+=1
    print("Extensions checked:",count)

def modes():
    seen={}
    count=Counter()
    for b in range(2,14):
        for E in masks(b):
            C,U,J=letters(b,E)
            seen.setdefault((int(C),int(U),int(J)),(b,E))
            expected=1 if C and J else 2 if U else 0
            assert (cc.periodic([],[(b,E)]) or 0) == expected
            count[expected]+=1
    assert sum(count.values())==8190 and len(seen)==8
    print("Stationary masks checked:",sum(count.values()))
    print("Stationary masks (0 means unbounded):", sorted(count.items()))


def graph_sandwich():
    # Use ORBIT's walk scanner. Its input is the full ordinary word dictionary,
    # not the digit mask, the phase alignment, the circle cost or a subset of distances.
    count = 0
    strict = [0,0]
    for p in range(1,7):
        for S in masks(p):
            U = ''.join('1' if i in S else '0' for i in range(p))
            for length in range(1,6):
                for B in masks(length):
                    x = ''.join(U if i in B else '0'*p for i in range(length))
                    r = p if any((i+1)%length in B for i in B) else 2*p
                    left = models.score(models.language(x,p))
                    right = models.score(models.language(x,r+1))
                    mid = cost(r,S)
                    assert left <= mid <= right, (p,S,length,B,left,mid,right)
                    count += 1
                    strict[0] += left < mid
                    strict[1] += mid < right
    assert min(strict)>0
    print('ORBIT bracketing:',count,'strict sides:',strict)


def directed():
    # Exhaust both labels, all 16 edge sets and a fixed start. Every ultimately
    # periodic test below is an actual path, with no pruning by flags.
    A,B,C,D = cc.DECIMAL
    E = (10,(0,2,6,9))
    masks0 = [A,B,C,D,E,(10,(0,1,6,9))]
    seen = Counter()
    direct = 0
    for nodes in product(masks0, repeat=2):
        for bits in range(16):
            g = [[w for w in range(2) if bits >> (2*v+w) & 1] for v in range(2)]
            tag,width = cc.paths(nodes,g)
            seen[tag]+=1
            trail = [(0,)]
            bounds = []
            for n in range(9):
                nxt = []
                for x in trail:
                    for w in g[x[-1]]:
                        for q in (1,2):
                            if q>len(x) or x[-q]!=w:
                                continue
                            prefix = [nodes[i] for i in x[:-q]]
                            loop = [nodes[i] for i in x[-q:]]
                            value=cc.periodic(prefix,loop)
                            bounds.append(value)
                            if len(prefix)<=2:
                                p,S = 1,(0,)
                                for b,mask in prefix:
                                    p,S=extend(p,S,b,mask)
                                sig = [letters(*a) for a in loop]
                                expected = (cost(p,S) if all(t[0] for t in sig) and any(t[2] for t in sig)
                                            else cost(2*p,S) if all(t[1] for t in sig) else None)
                                assert value==expected
                                direct+=1
                        nxt.append(x+(w,))
                trail = nxt
            if not bounds:
                assert (tag,width)==('empty',0)
            elif None in bounds:
                assert (tag,width)==('some unbounded',None)
            elif max(bounds)>200:
                assert (tag,width)==('all finite, no common bound',None)
            else:
                assert (tag,width)==('uniform',max(bounds)), (nodes,g,tag,width,max(bounds))
    assert len(seen)==4
    print('Directed graphs:',sum(seen.values()),'direct prefix checks:',direct,sorted(seen.items()))
    for r in range(1,41):
        assert cc.periodic([C]*r,[A])==10**(r-1)+2
    assert cc.periodic([], [C,E]) is None
    assert cc.periodic([], [C])==1 and cc.periodic([], [E])==2



def factorial_checks():
    from math import factorial
    checked = 0
    for q in range(1,81):
        for a in range(q+1):
            # For v>=q the sign of 2a-q suffices. Odd v fail forever at equality.
            failures=[v for v in range(1,2*q+4) if 2*(a*v//q)<v]
            if 2*a<=q:
                assert all(v in failures for v in range(1,2*q+4,2))
                continue
            if a==q:
                assert not failures
                continue
            L=failures[-1]
            assert L%2==1 and (2*a-q)*L < q <= (2*a-q)*(L+2)
            result=2*(factorial(L)-sum((j//2)*factorial(j) for j in range(1,L)))
            state=cc.traverse([(v+1,range(1+a*v//q)) for v in range(1,L+1)])
            assert state.F==result
            if L<=5:
                p,S=1,(0,)
                for v in range(1,L+1):
                    p,S=extend(p,S,v+1,range(1+a*v//q))
                assert result==cost(p,S)
            checked+=1
    print('Factorial fractions strictly between 1/2 and 1 checked:',checked)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    modes()
    check()
    graph_sandwich()
    directed()
    factorial_checks()
