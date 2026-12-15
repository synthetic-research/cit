"""C4.13 finite controls; exact rational arithmetic, not universal execution."""
from fractions import Fraction as F
from itertools import product, permutations
from collections import Counter, defaultdict
import random

def monomial(g,a):
    z=F(1)
    for x,n in zip(g,a):z*=x**n
    return z

def solve(cols,b):
    # Solve against independent columns, or return None if inconsistent.
    n=len(cols); M=[[F(c[i]) for c in cols]+[F(x)] for i,x in enumerate(b)];h=0
    for j in range(n):
        p=next((i for i in range(h,len(M)) if M[i][j]),None)
        if p is None:return None
        M[p],M[h]=M[h],M[p];z=M[h][j];M[h]=[x/z for x in M[h]]
        for i in range(len(M)):
            if i!=h:
                z=M[i][j];M[i]=[x-z*y for x,y in zip(M[i],M[h])]
        h+=1
    if any(row[-1] for row in M[h:]):return None
    return [M[i][-1] for i in range(n)]

def total(cols,weights,k):return tuple(sum(c[i]*w for c,w in zip(cols,weights)) for i in range(k))

def finite_corrections(rng,ct):
    for _ in range(80):
        m=rng.randint(2,3);g=tuple(F(rng.randint(1,5),2) for _ in range(m));G=sorted(set(permutations(g)))
        G=G[:rng.randint(1,len(G))];k=len(G)
        A=sorted(product(range(4),repeat=m),key=lambda a:(sum(a),a))
        V=[tuple(monomial(g,a) for g in G) for a in A]
        # Symmetric positive polynomial with common value. Give high-degree
        # tail tiny coefficients; do not truncate entire symmetric orbits.
        w=[F(1,100**sum(a)) for a in A];B=total(V,w,k)[0];w=[x/B for x in w]
        assert total(V,w,k)==(F(1),)*k
        J=[]
        for j,c in enumerate(V):
            if solve([V[i] for i in J],c) is None:J.append(j)
        assert len(J)<=k
        # Keep selected basis, remove one to several high-degree columns.
        tail=[j for j in range(len(A)//2,len(A)) if j not in J]
        for _ in range(8):
            drop=rng.sample(tail,rng.randint(1,min(5,len(tail))))
            delta=total([V[i] for i in drop],[w[i] for i in drop],k)
            h=solve([V[i] for i in J],delta);assert h is not None
            u=w.copy()
            for i in drop:u[i]=F(0)
            for j,c in zip(J,h):u[j]+=c
            if any(x<0 for x in u):ct['negative corrections discarded']+=1;continue
            assert total(V,u,k)==(F(1),)*k
            assert all(u[j]>0 for j in J)
            ct['positive finite corrections']+=1
            ct['omitted columns']+=len(drop)
        ct['normalised families']+=1

def balance(a,b):
    # Two copies of a nonunary point D, plus unary fillers to balance (a,b).
    n=2*max(a,b);T={i:[(('t',j),i) for j in range(n)] for i in range(2)};P={0:[],1:[]};labels={}
    for j in range(2):
        for i,c in enumerate((a,b)):P[i].extend((('D',j),i,h) for h in range(c))
    for i,c in enumerate((a,b)):
        P[i].extend((('u',i,j),i,0) for j in range(n-2*c))
    E=[];used=set();coords=[0]*a+[1]*b
    for i in coords[:2]:
        p=next(p for p in P[i] if p[0]==('D',0) and p not in used)
        t=next(t for t in T[i] if t[0] not in {q[0] for _,q in E})
        E.append((p,t));used.update((p,t))
    for i in range(2):
        pp=[p for p in P[i] if p not in used];tt=[t for t in T[i] if t not in used]
        assert len(pp)==len(tt);E.extend(zip(pp,tt))
    assert len({p for p,t in E})==len(E)==len({t for p,t in E})==2*n
    G=defaultdict(set)
    for p,t in E:
        assert p[1]==t[1];G[p[0]].add(t[0]);G[t[0]].add(p[0])
    seen={('D',0)};todo=list(seen)
    for u in todo:
        for v in G[u]-seen:seen.add(v);todo.append(v)
    assert sum(v[0]=='t' for v in seen)>=2
    return len(E)

def main():
    ct=Counter();rng=random.Random(717);finite_corrections(rng,ct)
    G=[(F(1),F(4)),(F(2),F(2)),(F(4),F(1))]
    for a,b in product(range(13),repeat=2):
        v=[monomial(g,(a,b)) for g in G]
        assert v[1]**2==v[0]*v[2]
        assert ((v[0]+v[2])/2==v[1])==(a==b)
        ct['geometric mean monomial controls']+=1
    for a,b in product(range(13),repeat=2):
        if a+b>=2:ct['matched links']+=balance(a,b);ct['mixed balance witnesses']+=1
    for i in range(1,31):
        x=F(i,7);y=4/x
        for n in range(1,9):
            assert monomial((x,y),(n,n))==4**n;ct['hyperbola evaluations']+=1
    print(dict(ct))
if __name__=='__main__':main()
