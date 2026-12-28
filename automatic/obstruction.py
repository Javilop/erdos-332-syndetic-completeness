"""Finite-state cross-check for the order and packing example in Section 8 of THINNING.tex."""
U=(0,2,4,11,14)
V=(0,2,6,9,14)
# States 0..7 are the U phases, 8 is the intermediate separator state,
# 9..16 the V phases. The input starts after the leading digit 1.
graph=[{d:(j+1)%8 for d in U} for j in range(8)]
graph[0][1]=8
graph.append({2:9})
graph.extend({d:9+(j+1)%8 for d in V} for j in range(8))


def need(ok):
    if not ok:
        raise ArithmeticError("unexpected state set")


def step(states,digit):
    result=set()
    for q,r,c,t in states:
        for x,u in graph[q].items():
            for y,v in graph[r].items():
                a=15*c+x-y-digit
                if a in (0,1):
                    result.add((u,v,a,(t+(x==14)-(y==14))%3))
    return frozenset(result)


def scan(states,digits):
    for digit in digits:
        states=step(states,digit)
    return states


def orbit(states,block):
    reached=set()
    while states not in reached:
        reached.add(states)
        states=scan(states,block)
    return reached


def run():
    # Identical prefixes leave the states in phase 6 in U or 4 in V
    # at the p-cut. The carry is zero and digit counts so far agree.
    initials=frozenset({(6,6,0,0),(13,13,0,0)})
    for q in (6,13):
        for x in (5,10):
            target=step(frozenset({(q,q,0,0)}),x)
            need(bool(target)==((q==6)==(x==10)))
    # Difference 17*(15^N-15^M), N-M positive multiple of 24,
    # M congruent to 2 mod 24. Read two 1s, N-M-2 digits 14,
    # two 13s, and M zeros. Exhaust all orbit states.
    before=scan(initials,(1,1)+(14,)*22)
    middle=orbit(before,(14,)*24)
    tails=0
    for inner in middle:
        tail=scan(inner,(13,13,0,0))
        for state in orbit(tail,(0,)*24):
            tails+=1
            accepted={t for u,v,c,t in state if (u,v,c)==(9,9,0)}
            need(accepted=={1})
            # Removing w=0 mod 8 digits also permits words ending
            # in U phase 2. Check both truncated languages together.
            truncated={t for u,v,c,t in state if c==0 and u in (2,9) and v in (2,9)}
            need(truncated=={1})
    print("All period-24 extensions checked:",len(middle),"middle states and",tails,"terminal states.")
    # Check that all words with fixed length pair have a positive
    # proportion of completions with the required residue.
    for alphabet in (U,V):
        for s in range(3):
            need(any((s+(x==14)+(y==14))%3==0 for x in alphabet for y in alphabet))
    print("All completion residues achievable.")
    A=set(U)|set(V)|{1,2}
    W={15*x+y for x in A for y in A}
    for c in (9,25):
        counts=[sum(x%c==i for x in W) for i in range(c)]
        need(9*max(counts)<=7*(225//c))
        print("Progression test modulus", c, counts)


if __name__=="__main__":
    run()
