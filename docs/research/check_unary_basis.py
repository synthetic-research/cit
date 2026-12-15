"""C4.5: finite checks of monomial bounds, star polynomials, and cover growth.
Needs D31 check_H_frames.py on PYTHONPATH. Not a universal orthogonality solver.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from collections import Counter
from math import factorial
import random
from check_H_frames import V,P,quotient,ren

def power(w,a):
    z=Q(1)
    for x,n in zip(w,a):z*=x**n
    return z

def moment_checks(rng,ct):
    for _ in range(200):
        m=rng.randrange(1,4)
        # squares ensure an exact rational geometric mean
        p=tuple(Q(rng.randrange(1,7),rng.randrange(1,5)) for _ in range(m))
        q=tuple(Q(rng.randrange(1,7),rng.randrange(1,5)) for _ in range(m))
        G=[tuple(x*x for x in p),tuple(x*x for x in q),tuple(Q(0) for x in p)]
        w=tuple(x*y*Q(rng.randrange(1,5),4) for x,y in zip(p,q))
        mass=Q(0);upper=Q(0)
        for a in product(range(5),repeat=m):
            n=sum(a)
            if not n:continue
            M=max(power(g,a) for g in G);k=Q(1,(n+1)**(m+2))
            assert power(w,a)<=M
            mass+=k*power(w,a)/M;upper+=k
            ct['monomial inequalities']+=1
        assert mass<=upper;ct['normalized finite sum checks']+=1
    G=[(Q(4),Q(1,4)),(Q(1,4),Q(4))];w=(Q(2),Q(2));a=(1,1)
    assert power(w,a)>max(power(g,a) for g in G)
    terms=[]
    for k in range(1,31):
        b=tuple(k*n for n in a);M=max(power(g,b) for g in G)
        assert M==max(power(g,a) for g in G)**k
        terms.append(power(w,b)/M/Q((2*k+1)**4))
        ct['separating powers']+=1
    assert terms[-1]>10**10

def star_checks(rng,ct):
    palette=['c','d',P('c','d')]
    def term():return rng.choice([V('x'),V('y'),'c','d',P(V('x'),V('y')),P(V('x'),V('x'))])
    for _ in range(300):
        r=rng.randrange(1,5);D=[term() for _ in range(r)];w=[Q(rng.randrange(0,5),3) for _ in palette];poly=Counter();direct=Q(0)
        for I in product(range(3),repeat=r):
            # all matching equations must hold simultaneously, not independently
            E=list(zip(D,[palette[i] for i in I]))
            if quotient(D+[palette[i] for i in I],E) is None:continue
            a=tuple(I.count(i) for i in range(3));poly[a]+=1
            z=Q(1)
            for i in I:z*=w[i]
            direct+=z;ct['accepted star assignments']+=1
        assert direct==sum((c*power(w,a) for a,c in poly.items()),Q(0))
        ct['star polynomial checks']+=1

def cycles(n):
    for p in permutations(range(n)):
        s={0};i=p[0]
        while i not in s:s.add(i);i=p[i]
        if len(s)==n:yield p

def rooted_code(adj,types,root):
    order=[root];ids={root:0};rows=[]
    for u in order:
        row=[]
        for v,q in adj[u]:
            if v not in ids:ids[v]=len(order);order.append(v)
            row.append((ids[v],q))
        rows.append((types[u],tuple(row)))
    assert len(order)==len(adj)
    return tuple(rows)

def cover_checks(ct):
    # Base K_{3,2}; edges (L_i port j, R_j port i). Tree edges
    # (i,0) all i and (0,1); two non-tree edges (1,1),(2,1).
    # All L's have identical source type; all R's also identical (one label).
    for n in range(1,5):
        native={};colored={};identity=tuple(range(n));N=5*n
        for p,q in product(list(cycles(n)),list(permutations(range(n)))):
            adj=[[None]*2 for _ in range(3*n)]+[[None]*3 for _ in range(2*n)]
            for i,j in product(range(3),range(2)):
                perm=p if (i,j)==(1,1) else q if (i,j)==(2,1) else identity
                for h,k in enumerate(perm):
                    a=i*n+h;b=(3+j)*n+k;adj[a][j]=(b,i);adj[b][i]=(a,j)
            def get(types):
                codes=[rooted_code(adj,types,k) for k in range(N)];c=min(codes);return c,codes.count(c)
            c,a=get([i//n for i in range(N)]);colored[c]=a
            c,a=get([0]*(3*n)+[1]*(2*n));native[c]=a
            ct['connected labelled covers']+=1
        mass=sum((Q(1,a) for a in colored.values()),Q(0))
        assert mass==Q(factorial(n-1)*factorial(n),factorial(n))
        assert all(a<=N for a in native.values())
        assert len(native)*5**N>=len(colored)
        ct['cover mass comparisons']+=1
        ct['native cover classes']+=len(native)
        print('cover n=',n,'coloured classes=',len(colored),'native classes=',len(native),'decorated mass=',mass)

def main():
    rng=random.Random(711);ct=Counter();moment_checks(rng,ct);star_checks(rng,ct);cover_checks(ct);print(dict(ct))
if __name__=='__main__':main()
