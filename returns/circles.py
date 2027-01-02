"""Generate and validate short contradiction cycles for quadratic windows."""
from math import lcm
import json
from pathlib import Path
M=1000000
D=lcm(M,499,500,8)
v=list(range(-23,24))
pairs=[(i,j,(j-i)*(D//M),(j*j-i*i)*(D//(499 if j*j>i*i else 500))+7*D//8) for i in v for j in v if i!=j]
def cycle(a,b):
    # Either the difference constraints are consistent or we return a negative cycle.
    edge=[(i,j,(c+(a if m<0 else b)*m)//D) for i,j,m,c in pairs]
    old={i:0 for i in v}; prev={}
    for _ in v:
        t=None
        for i,j,w in edge:
            if old[i]+w<old[j]:
                old[j]=old[i]+w;prev[j]=(i,w);t=j
        if t==None:return
    assert t is not None
    for _ in v:t=prev[t][0]
    start=t; path=[]
    while True:
        i,w=prev[t];path.append([i,w,t]);t=i
        if t==start:break
    path.reverse()
    assert sum(w for _,w,_ in path)<0
    return path
def certificate():
    a=0
    result=[]
    while a<M//2:
        lo=a;hi=M//2+1
        while hi>lo+1:
            t=(lo+hi)//2
            if cycle(a,t):lo=t
            else:hi=t
        assert lo>a, a
        path=cycle(a,lo);result.append([a,lo,path])
        a=lo
    return result
if __name__=="__main__":
    cs=certificate()
    print(len(cs),sum(len(x[2]) for x in cs),max(len(x[2]) for x in cs))
    print(cs[0],cs[-1])
    Path('cycles.json').write_text(json.dumps(cs,separators=(',',':'))+'\n')
