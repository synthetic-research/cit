"""D34: SAT-to-native-star reduction; independent quotient checks."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'d31'))
from check_H_frames import V,P,ren,quotient,build,ht
from itertools import product
from collections import Counter
import random

# F is a list of clauses of (variable index, required truth value).
# A graph of stages: two branches per variable, one branch per literal of clause.
# Each occurrence supplies a forbidden pair of edges: false branch, literal branch.
def reduce(F,n):
    occ=[(j,k,x,b) for j,C in enumerate(F) for k,(x,b) in enumerate(C)]
    assert all(F) and all(0<=x<n for j,k,x,b in occ)
    nextv=n+len(F)+1
    def fresh():
        nonlocal nextv
        a=nextv;nextv+=1;return a
    blocked={};literal={};free=[]
    for x in range(n):
        for b in (0,1):
            ids=[(j,k) for j,k,y,z in occ if y==x and z!=b]
            if not ids:free.append((x,x+1));continue
            path=[x]+[fresh() for _ in ids[1:]]+[x+1]
            for i,e in enumerate(ids):blocked[e]=(path[i],path[i+1])
    for j,k,x,b in occ:literal[j,k]=(n+j,n+j+1)
    center=[];leaves=[];options=[];edges=[]
    def port(t,alts,es):
        q=len(center);center.append((q,1,t));opts=[]
        for a in alts:
            leaves.append([(q,0,a)]);opts.append(len(leaves))
        options.append(opts);edges.append(es)
    a,b,c=V('a'),V('b'),V('c')
    for j,k,x,z in occ:
        u,v=blocked[j,k];s,t=literal[j,k]
        port(P(P(V(u),V(v)),P(V(s),V(t))),
             [P(P(a,a),P(b,c)),P(P(b,c),P(a,a))],[(u,v),(s,t)])
    for u,v in free:port(P(V(u),V(v)),[P(a,a)],[(u,v)])
    port(V(0),['c'],[]);port(V(n+len(F)),['d'],[])
    return [center]+leaves,options,edges,nextv

def oracle(C,options,choice):
    types=[0];links=[]
    for q,k in enumerate(choice):
        if k<0:continue
        types.append(options[q][k]);links.append(((0,q),(len(types)-1,0)))
    T={(i,p):ren(t,i) for i,k in enumerate(types) for p,(_,_,t) in enumerate(C[k])}
    return quotient(T.values(),[(T[a],T[b]) for a,b in links])

def graph_clash(n,edges,choice):
    if min(choice[-2:])<0:return False
    par=list(range(n))
    def root(a):
        while par[a]!=a:a=par[a]
        return a
    for es,k in zip(edges,choice):
        if es and k>=0:
            a,b=es[k];par[root(a)]=root(b)
    return root

def test(F,n,ct,rng):
    C,O,E,N=reduce(F,n);end=n+len(F)
    _,R,_=build(C)
    assert all(set(R[0,q])=={(k,0) for k in ks} for q,ks in enumerate(O))
    assert all(R[k,0]==[(0,q)] for q,ks in enumerate(O) for k in ks)
    assert max(ht(t) for c in C for _,_,t in c)<=2
    sat=any(all(any(a[x]==b for x,b in c) for c in F) for a in product((0,1),repeat=n))
    bad=False
    def verify(choice):
        nonlocal bad
        r=graph_clash(N,E,choice);expected=bool(r and r(0)==r(end))
        h=oracle(C,O,choice);assert (h is None)==expected,(F,choice,h,expected)
        assert h is None or h<=2
        ct['clash' if expected else 'soluble']+=1
        return expected
    for choice in product(*(range(len(ks)) for ks in O)):
        bad|=verify(choice);ct['full selections']+=1
    assert sat==bad,(F,sat,bad)
    ct['SAT' if sat else 'UNSAT']+=1
    for _ in range(10):
        choice=tuple(rng.randrange(-1,len(ks)) for ks in O)
        b=verify(choice);assert not b or sat;ct['partial selections']+=1
    # Direct construction from each truth assignment: select all false-branch
    # edges and enable all true literals (the two selections never conflict).
    for a in product((0,1),repeat=n):
        ch=[0 if a[x]!=b else 1 for c in F for x,b in c]+[0]*(len(O)-sum(map(len,F)))
        assert verify(ch)==all(any(a[x]==b for x,b in c) for c in F)
        ct['assignment selections']+=1

def main():
    rng=random.Random(703);ct=Counter()
    for _ in range(120):
        n=rng.randrange(1,5);F=[];budget=8
        for j in range(rng.randrange(1,5)):
            if not budget:break
            k=rng.randrange(1,min(n,3,budget)+1);budget-=k
            F.append([(x,rng.randrange(2)) for x in rng.sample(range(n),k)])
        test(F,n,ct,rng)
    # Explicit contradictory units, tautology with repeated variable, unused variable.
    for F,n in [([[(0,0)],[(0,1)]],1),([[(0,0),(0,1)]],1),([[(0,1)]],3)]:test(F,n,ct,rng)
    print(dict(ct))
if __name__=='__main__':main()
