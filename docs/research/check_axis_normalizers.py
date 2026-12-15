"""Finite rational checks of C4.12. Not a universal execution oracle."""
from fractions import Fraction as F
from itertools import product
from collections import Counter, defaultdict
from math import lcm
import random

def add(p,q,k=F(1)):
    r=p.copy()
    for a,c in q.items(): r[a]=r.get(a,F(0))+k*c
    return {a:c for a,c in r.items() if c}

def mul(p,q):
    r=defaultdict(F)
    for a,c in p.items():
        for b,d in q.items(): r[tuple(x+y for x,y in zip(a,b))]+=c*d
    return {a:c for a,c in r.items() if c}

def ev(p,w):
    ans=F(0)
    for a,c in p.items():
        for x,n in zip(w,a): c*=x**n
        ans+=c
    return ans

def certificate(G,r,Q):
    m=len(r);zero=(0,)*m;one={zero:F(1)}
    L=ev(Q,G[0]);assert all(ev(Q,g)==L for g in G)
    P=one
    for g in G:
        S={}
        for i,k in enumerate(r):
            a=tuple(k if j==i else 0 for j in range(m))
            d={a:F(1),zero:-g[i]**k}
            S=add(S,mul(d,d))
        P=mul(P,S)
    R=one;T=one
    for _ in range(2*len(G)):
        T=mul(T,Q);R=add(R,T)
    assert all(R.get(a,0)>0 for a in P)
    eps=min([F(1)]+[R[a]/(-2*c) for a,c in P.items() if c<0])
    S=add(R,P,eps);assert all(c>=0 for c in S.values())
    assert all(ev(P,g)==0 and ev(S,g)==ev(R,g)==sum(L**j for j in range(2*len(G)+1)) for g in G)
    return P,R,S,eps

def balance(a,r):
    # One point of count a, copied N times; test centre i has r_i sockets.
    # Predesignate two edges from point 0 to distinct test vertices.
    N=2*lcm(*r);coords=[i for i,n in enumerate(a) for _ in range(n)]
    assert len(coords)>=2
    T=defaultdict(list);P=defaultdict(list);adj=defaultdict(set)
    for i,n in enumerate(a):
        for u in range(N):P[i].extend((('p',u),i,h) for h in range(n))
        for v in range(N*n//r[i]):T[i].extend((('t',i,v),i,h) for h in range(r[i]))
    E=[];used=set()
    for i in coords[:2]:
        p=next(p for p in P[i] if p[0]==('p',0) and p not in used)
        t=next(t for t in T[i] if t[0] not in {e[1][0] for e in E})
        E.append((p,t));used.add(p);used.add(t)
    for i in range(len(a)):
        pp=[p for p in P[i] if p not in used];tt=[t for t in T[i] if t not in used]
        assert len(pp)==len(tt);E.extend(zip(pp,tt))
    assert len({p for p,t in E})==len(E)==sum(a)*N
    assert len({t for p,t in E})==len(E)
    for p,t in E:
        assert p[1]==t[1];adj[p[0]].add(t[0]);adj[t[0]].add(p[0])
    todo=[('p',0)];seen=set(todo)
    for u in todo:
        for v in adj[u]-seen:seen.add(v);todo.append(v)
    assert sum(u[0]=='t' for u in seen)>=2
    return len(E)

def main():
    rng=random.Random(716);ct=Counter()
    # Q = sum_i x_i^r_i; permutations within equally powered groups give
    # common evaluations. Vary the common degree and scalar normalization.
    for _ in range(80):
        m=rng.randint(1,3);k=rng.randint(1,3);r=(k,)*m
        g=tuple(F(rng.randint(1,5),2) for _ in range(m))
        G=sorted({tuple(g[i] for i in idx) for idx in __import__('itertools').permutations(range(m))})
        G=G[:rng.randint(1,min(3,len(G)))];zero=(0,)*m
        Q={tuple(k if j==i else 0 for j in range(m)):F(1) for i in range(m)}
        P,R,S,eps=certificate(G,r,Q);ct['certificates']+=1
        for w in product([F(0),F(1,2),F(1),F(2),F(3)],repeat=m):
            p=ev(P,w);assert p>=0 and (p==0)==(w in G)
            assert ev(S,w)==ev(R,w)+eps*p;ct['polynomial evaluations']+=1
    # Strictly stronger than a common positive linear normalizer.
    G=[(F(1),F(7)),(F(5),F(5)),(F(7),F(1))]
    Q={(2,0):F(1),(0,2):F(1)};P,R,S,e=certificate(G,(2,2),Q)
    assert (G[1][0]-G[0][0])*(G[2][1]-G[0][1])-(G[1][1]-G[0][1])*(G[2][0]-G[0][0])!=0
    ct['nonlinear-only normalizer controls']+=1
    for _ in range(300):
        m=rng.randint(1,4);a=tuple(rng.randint(0,4) for _ in range(m));r=tuple(rng.randint(1,5) for _ in range(m))
        if sum(a)<2:continue
        ct['matched links']+=balance(a,r);ct['balance witnesses']+=1
    for _ in range(100):
        # Nonnegative polynomial in number of test instances: linear iff
        # scaling by 1/2 agrees with half of the mass at 1.
        A=[F(rng.randint(0,6),7) for _ in range(rng.randint(1,8))]
        gap=sum(A)/2-sum(c*F(1,2)**(i+1) for i,c in enumerate(A))
        assert gap>=0 and (gap==0)==(not any(A[1:]));ct['scaling controls']+=1
    print(dict(ct))
if __name__=='__main__':main()
