"""Finite tests of C4.6 rational cones, marked faces, and balancing witnesses.
No universal orthogonality oracle. Exact arithmetic throughout.
"""
from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter,defaultdict
from math import gcd,lcm
from functools import reduce
import random

def norm(row):
    g=reduce(gcd,map(abs,row),0)
    return tuple(x//g for x in row) if g else tuple(row)

def inequalities(A,m):
    # x=M lambda, lambda>=0; eliminate lambda by Fourier-Motzkin.
    k=len(A);rows=[]
    for j in range(m):
        r=tuple(int(j==i) for i in range(m))+tuple(-a[j] for a in A)
        rows.extend([r,tuple(-x for x in r)])
    for i in range(k):rows.append((0,)*m+tuple(int(i==j) for j in range(k)))
    rows=set(rows)
    for _ in range(k):
        pos=[r for r in rows if r[-1]>0];neg=[r for r in rows if r[-1]<0]
        new={norm(r[:-1]) for r in rows if r[-1]==0}
        for p in pos:
            for n in neg:new.add(norm(tuple(p[-1]*b-n[-1]*a for a,b in zip(p[:-1],n[:-1]))))
        rows=new
    return sorted(r for r in rows if any(r))

def dot(a,b):return sum(x*y for x,y in zip(a,b))

def basic_solution(A,v,J):
    # Independent rational linear solver for a selected column subset.
    k=len(J);M=[[F(A[j][i]) for j in J]+[F(x)] for i,x in enumerate(v)];h=0
    for j in range(k):
        p=next((i for i in range(h,len(M)) if M[i][j]),None)
        if p is None:return None
        M[h],M[p]=M[p],M[h];s=M[h][j];M[h]=[x/s for x in M[h]]
        for i in range(len(M)):
            if i!=h:
                s=M[i][j];M[i]=[x-s*y for x,y in zip(M[i],M[h])]
        h+=1
    if any(r[-1] for r in M[h:]):return None
    ans=[M[i][-1] for i in range(k)]
    if any(x<0 for x in ans):return None
    out=[F(0)]*len(A)
    for j,x in zip(J,ans):out[j]=x
    return out

def solutions(A,v):
    for k in range(min(len(v),len(A))+1):
        for J in combinations(range(len(A)),k):
            q=basic_solution(A,v,J)
            if q is not None:yield q

def marked_regions(A,L,marked):
    # Each marked ray contributes the conjunction of (row, strict?) constraints.
    return [[(r,dot(r,A[j])>0) for r in L] for j in marked]

def accepts(R,v):return all(dot(r,v)>0 if s else dot(r,v)>=0 for r,s in R)

def violation(R,v):return next(((r,s) for r,s in R if not (dot(r,v)>0 if s else dot(r,v)>=0)),None)

def check_balance(A,v,q,marked,ct):
    # Construct integer multiplicities by clearing denominators. Actual
    # instances are ground; equal-coordinate ports are paired bijectively.
    n=lcm(*(x.denominator for x in q)) if q else 1
    multiplicities=[int(x*n) for x in q]
    assert tuple(sum(k*a[i] for k,a in zip(multiplicities,A)) for i in range(len(v)))==tuple(n*x for x in v)
    if not any(v) or n*sum(v)>300:return
    # n test instances of vector v, and the generator multiset.
    P=defaultdict(list);T=defaultdict(list);flags={};i=0
    for j,k in enumerate(multiplicities):
        for _ in range(k):
            flags[i]=(j in marked)
            for a,c in enumerate(A[j]):P[a].extend((i,a,h) for h in range(c))
            i+=1
    for j in range(n):
        for a,c in enumerate(v):T[a].extend((i+j,a,h) for h in range(c))
    E=[]
    for a in range(len(v)):
        assert len(P[a])==len(T[a]);E.extend(zip(P[a],T[a]))
    assert len({p for e in E for p in e})==2*len(E)
    G=defaultdict(set)
    for p,t in E:assert p[1]==t[1];G[p[0]].add(t[0]);G[t[0]].add(p[0])
    seen=set();any_mark=False
    for u in G:
        if u in seen:continue
        todo=[u];seen.add(u)
        for z in todo:
            for t in G[z]-seen:seen.add(t);todo.append(t)
        assert any(z<i for z in todo) and any(z>=i for z in todo)
        any_mark|=any(flags.get(z,False) for z in todo)
        ct['connected components']+=1
    assert any_mark==any(k and j in marked for j,k in enumerate(multiplicities))
    ct['integer balancing witnesses']+=1

def main():
    rng=random.Random(712);ct=Counter()
    for _ in range(80):
        m=rng.randrange(1,4);families=[];allC=[];allD=[]
        for j in range(rng.randrange(1,4)):
            A=[tuple(rng.randrange(3) for _ in range(m)) for _ in range(rng.randrange(0,4))];A=[a for a in A if any(a)]
            marked={i for i in range(len(A)) if rng.random()<.5};L=inequalities(A,m)
            C=[(r,False) for r in L];D=marked_regions(A,L,marked)
            families.append((A,marked,C,D));allC.append(C);allD.extend(D)
        buckets=[defaultdict(list),defaultdict(list)]
        for v in product(range(4),repeat=m):
            for A,M,C,D in families:
                Q=list(solutions(A,v));b=bool(Q);h=any(any(q[j]>0 for j in M) for q in Q)
                assert b==accepts(C,v);assert h==any(accepts(R,v) for R in D)
                ct['cone membership comparisons']+=1;ct['marked membership comparisons']+=1
                if Q and any(v) and rng.random()<.15:
                    q=next((q for q in Q if any(q[j]>0 for j in M)),Q[0]);check_balance(A,v,q,M,ct)
            if not any(v):continue
            for i,R in enumerate((allC,allD)):
                if not any(accepts(S,v) for S in R):
                    k=tuple(violation(S,v) for S in R);assert None not in k;buckets[i][k].append(v);ct['outside region assignments']+=1
        for R,B in zip((allC,allD),buckets):
            for k,vs in B.items():
                for _ in range(min(5,len(vs)**2)):
                    a,b=rng.choice(vs),rng.choice(vs);v=tuple(x+y for x,y in zip(a,b))
                    assert not any(accepts(S,v) for S in R)
                    assert all(dot(row,v)<=0 if strict else dot(row,v)<0 for row,strict in k)
                    ct['region sum comparisons']+=1
    # Two rays: individually legal clauses but their mixture is excluded.
    C=[[(r,False) for r in inequalities([a],2)] for a in [(1,0),(0,1)]]
    assert all(any(accepts(S,a) for S in C) for a in [(1,0),(0,1)])
    assert not any(accepts(S,(1,1)) for S in C)
    # Mixed plain marker: marked e1, unmarked e2; marked balances iff x>0.
    A=[(1,0),(0,1)];L=inequalities(A,2);D=marked_regions(A,L,{0})
    assert accepts(D[0],(1,1)) and not accepts(D[0],(0,1))
    print(dict(ct));print('two-ray mixture and marked-face controls passed')
if __name__=='__main__':main()
