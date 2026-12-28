"""Independent checks for the component and carry calculations in THINNING."""
from collections import defaultdict, deque
from fractions import Fraction
from itertools import product, combinations
from math import gcd,lcm
from random import Random


import thinning


def require(ok, detail=None):
    if not ok:
        raise ArithmeticError(detail)


def classes(graph, final):
    # Reflexive transitive closure by Warshall's algorithm.
    n=len(graph)
    relation=[set(row.values()) | {q} for q,row in enumerate(graph)]
    for k in range(n):
        for row in relation:
            if k in row:
                row.update(relation[k])
    trim={i for i in relation[0] if relation[i] & final}
    classes=[]
    for i in sorted(trim):
        cls=tuple(j for j in sorted(trim) if i in relation[j] and j in relation[i])
        if i==cls[0] and (len(cls)>1 or i in graph[i].values()):
            classes.append(cls)
    return trim,classes


def critical(base,graph,classes):
    # Distinct algebraic-integer Perron roots alpha,beta of components
    # with d,e vertices differ by at least (2*base)^(1-de). The norm of
    # alpha-beta is a nonzero integer, the other conjugates have size <=2b.
    if len(classes)<=1:
        return classes
    degree=max(len(A)*len(B) for A,B in combinations(classes,2))
    epsilon=Fraction(1,8*(2*base)**(degree-1))
    intervals={}
    for A in classes:
        v={q:1 for q in A}
        for _ in range(5000):
            w={q:v[q]+sum(v[t] for t in graph[q].values() if t in v) for q in A}
            ratios=[Fraction(w[q],v[q]) for q in A]
            low,high=min(ratios)-1,max(ratios)-1
            if high-low<=epsilon:
                intervals[A]=(low,high)
                break
            v=w
        else:
            raise TimeoutError(A)
    return [A for A,(low,high) in intervals.items()
            if high>=max(x for x,_ in intervals.values())]


def period(A,g):
    # Enumerate primitive simple cycles by a depth-first search.
    h=0
    for root in A:
        todo=[(root,)]
        for path in todo:
            for v in set(g[path[-1]].values()).intersection(A):
                if v==root:
                    h=gcd(h,len(path))
                elif v not in path and v>root:
                    todo.append(path+(v,))
    require(h>0)
    return h


def marks(g,final,trim,crit):
    per={A:period(A,g) for A in crit}
    H=lcm(*per.values())
    which={u:A for A in crit for u in A}
    hits=set()
    # Guess the final phase first, then move forward.
    for phase in range(H):
        todo=deque([(0,0,())])
        visited=set()
        while todo:
            q,n,chosen=todo.popleft()
            if (q,n,chosen) in visited:
                continue
            visited.add((q,n,chosen))
            A=which.get(q)
            if A and (n-phase)%per[A]==0 and all(t not in A for t in chosen):
                todo.append((q,n,chosen+(q,)))
            if q in final and n==phase:
                hits.add(chosen)
            for y in set(g[q].values())&trim:
                todo.append((y,(n+1)%H,chosen))
    r=max(map(len,hits))
    return {t for t in hits if len(t)==r},which


def fullcarry(base,g,which,qvec):
    # All discrepancies -2,...,2. Read the language backwards by
    # taking inverse images of the full terminal set. Monotonicity
    # allows retaining just minimal columns after each saturation.
    # Close the initial pairs under synchronized steps. A pair of
    # unequal cyclic phases is unreachable and contributes no transitions.
    pairs={(q,q) for q in qvec}
    todo=list(pairs)
    for u,v in todo:
        for r in set(g[u].values()).intersection(which[u]):
            for t in set(g[v].values()).intersection(which[v]):
                if (r,t) not in pairs:
                    pairs.add((r,t))
                    todo.append((r,t))
    states=sorted((u,v,c) for u,v in pairs for c in range(-2,3))
    bits={s:1<<i for i,s in enumerate(states)}
    rows=[[] for _ in range(base)]
    for s in states:
        u,v,c=s
        for x in range(base):
            transitions=0
            for a,r in g[u].items():
                for b,t in g[v].items():
                    if r in which[u] and t in which[v]:
                        transitions |= bits.get((r,t,base*c+a-b-x),0)
            rows[x].append(transitions)
    start=sum(bits[q,q,0] for q in qvec)
    orbit=set()
    while start not in orbit:
        orbit.add(start)
        nxt=0
        while start:
            bit=start & -start
            start ^= bit
            nxt |= rows[0][bit.bit_length()-1]
        start=nxt
    # If the eventual cycle state rejects a word, all its zero-prefix
    # predecessors reject the same word with additional leading zeroes.
    full=(1<<len(states))-1
    columns={full}
    queue=deque([full])
    while queue:
        col=queue.popleft()
        if col not in columns:
            continue
        if not (col&start):
            return False
        for row in rows:
            pre=sum(1<<i for i,m in enumerate(row) if m&col)
            if any(pre&old==old for old in columns):
                continue
            columns={old for old in columns if pre&old!=pre}
            columns.add(pre)
            queue.append(pre)
    return True


def compare(target,b,g,f):
    trim,C=classes(g,f)
    if not C:
        try:
            target.classify(b,g,f)
        except ValueError:
            return 0
        raise ArithmeticError(("expected finite",g,f))
    criticals=critical(b,g,C)
    qs,idx=marks(g,f,trim,criticals)
    got=target.components(b,g,f)
    require(got[0]==trim and set(got[2])==set(idx),(g,f,criticals,got))
    result={q:fullcarry(b,g,idx,q) for q in qs}
    actual=target.classify(b,g,f)
    require(actual==(all(result.values()),result),(g,f,result,actual))
    return 1


def examples(t):
    # The connector examples and the period-eight model from Section 8.
    for longer in (True,False):
        g=t.phase_graph(longer)
        compare(t,4,g,{7})
        trim,C=classes(g,{7})
        qs,which=marks(g,{7},trim,critical(4,g,C))
        require(qs==set(t.classify(4,g,{7})[1]) and len(qs)==9)
        require(all(((q-1)%2)==int(not longer) and (r-7)%2==0 for q,r in qs))
        states={(0,0,0)}
        def step(states,d):
            return {(u-1,v-1,z) for a,b,c in states
                    for x,u in g[a+1].items() if u<=6
                    for y,v in g[b+1].items() if v<=6
                    if 0<=(z:=4*c+x-y-d)<=1}
        for _ in range(4):
            states=step(states,0)
        require(states=={(0,0,0),(2,2,0),(4,4,0),(4,4,1)},states)
        require(states==step(step(states,0),0))
        for d,expected in [(3,{330,331,510,530,551}),(1,{440}),(3,{530}),(3,set())]:
            states=step(states,d)
            require({100*a+10*b+c for a,b,c in states}==expected,states)
        print("phase",longer,t.classify(4,g,{7}))
    U={0,2,4,11,14}
    V={0,2,6,9,14}
    g=[{1:1}]+[{d:1+(q+1)%8 for d in U} for q in range(8)]
    g[1][1]=9
    g.append({2:10})
    g.extend({d:10+(q+1)%8 for d in V} for q in range(8))
    # Equal radius by constant row sums. Test the period-eight model
    # on the optimized implementation; the full-carry graph in this
    # deterministic phase case has only synchronized diagonal pairs.
    compare(t,15,g,{10})
    require(t.classify(15,g,{10})==(True,{(3,10):True}))
    print("order constraint",t.classify(15,g,{10}))


def run():
    t=thinning
    examples(t)
    count=good=0
    for entries in product((-1,0,1,2),repeat=5):
        g=[{1:entries[0]} if entries[0]>=0 else {}]
        g.extend({d:v for d,v in enumerate(entries[q:q+2]) if v>=0} for q in (1,3))
        for f in ({1},{2},{1,2}):
            good+=compare(t,2,g,f)
            count+=1
    print("three labelled binary states, nonempty final subset excluding 0, no initial zero transition",count,good)
    rng=Random(332)
    sample=finite=0
    for _ in range(500):
        n=rng.randrange(3,6)
        b=rng.randrange(2,5)
        g=[{d:rng.randrange(n) for d in range(int(i==0),b) if rng.random()<0.7}
           for i in range(n)]
        f={x for x in range(1,n) if rng.random()<0.6}
        finite+=1-compare(t,b,g,f)
        sample+=1
    print("random controls including finite languages",sample,"finite",finite)


if __name__=="__main__":
    run()
