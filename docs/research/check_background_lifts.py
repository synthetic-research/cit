"""C4.10: finite rational checks of the background extension and rescaling lemma.
Requires C4.6 check_count_cones.py. Not a native execution solver.
"""
from check_count_cones import solutions
from itertools import product
from collections import Counter
from fractions import Fraction as Q
from math import lcm
import random

Z=(0,0)
V=[a for a in product(range(3),repeat=2) if a!=Z]
def total(A,q):return tuple(sum(a[i]*v for a,v in zip(A,q)) for i in range(2))
def intersect(A,B,ma=(),mb=()):
    # Normalise point multiplicities to sum 1. All columns nonzero and
    # nonnegative before signing, so the feasible polytope is bounded.
    cols=[(*a,1) for a in A]+[(-b[0],-b[1],0) for b in B]
    for q in solutions(cols,(0,0,1)):
        if ma or mb:
            if not any(q[i]>0 for i in ma) and not any(q[len(A)+j]>0 for j in mb):continue
        assert total(A,q[:len(A)])==total(B,q[len(A):])
        return q[:len(A)],q[len(A):]
    return None

def side(rng):
    # Construct an unmarked legal background. Positivity comes either
    # from an actual intersection or from a scalar on either side.
    A=rng.sample(V,rng.randrange(1,3));T=[]
    scalar=bool(rng.randrange(2))
    for _ in range(rng.randrange(1,3)):
        B=rng.sample(V,rng.randrange(1,4));M={j for j in range(len(B)) if rng.randrange(2)}
        if M and intersect(A,B,mb=M):continue
        if not scalar and not intersect(A,B):continue
        T.append((B,M))
    if not T:return side(rng)
    return A,T,scalar

def extension(S,a,marked):
    A,T,_=S
    if a==Z:return None
    for B,M in T:
        q=intersect(A+[a],B,ma=[len(A)] if marked else (),mb=M) if marked or M else None
        if q:
            p,b=q;assert p[-1]>0 # otherwise original background forbidden
            kind='D' if any(b[j]>0 for j in M) else 'C'
            assert kind=='D' or marked
            return kind,A,B,M,p,b
    return None

def expand(w):
    kind,A,B,M,p,b=w
    # Normalize to one copy of added centre, then clear denominators.
    p=[q/p[-1] for q in p];z=total(A+[Z],p)
    return p[:-1],z

def main():
    rng=random.Random(714);ct=Counter()
    for _ in range(180):
        S,T=side(rng),side(rng);ct['pairs']+=1
        if not S[2] and not T[2]:ct['pairs without scalar backgrounds']+=1
        a,b=rng.choice(V+[Z]),rng.choice(V+[Z])
        if a==b==Z:continue
        L,R=extension(S,a,False),extension(T,b,False)
        for W in (L,R):
            if W:
                assert W[0]=='D';ct['unmarked extension conflicts']+=1
        if L or R:continue
        M,N=extension(S,a,True),extension(T,b,True)
        for W in (M,N):
            if W:
                assert W[0]=='C';ct['marked extension conflicts']+=1
        if (a==Z or M) and (b==Z or N):
            # Each nonzero projection has a forbidden marked extension.
            # Scale both rational decompositions to the same number of
            # original mixed witness copies, using only original pure clauses.
            P=[];B=[]
            for v,W in [(a,M),(b,N)]:
                if W is None:P.append([]);B.append([]);continue
                _,A,C,_,p,q=W;s=p[-1]
                P.append([x/s for x in p[:-1]]);B.append([x/s for x in q]);ct['normalised projection witnesses']+=1
                assert tuple(x+y for x,y in zip(v,total(A,P[-1])))==total(C,B[-1])
            d=lcm(*(x.denominator for row in P+B for x in row))
            for row in P+B:assert all((x*d).denominator==1 for x in row)
            ct['common integer scale checks']+=1
    print(dict(ct))
if __name__=='__main__':main()
