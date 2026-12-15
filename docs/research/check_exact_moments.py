"""C4.11: exact arithmetic checks of finite moment certificates.
No universal orthogonality solver. Seed 715.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
import random


def monomial(z,a):
    p=Q(1)
    for x,n in zip(z,a):p*=x**n
    return p


def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c


def evaluate(P,t):
    z=Q(0)
    for x in reversed(P):z=z*t+x
    return z


def solve(A,b):
    M=[list(map(Q,r))+[Q(t)] for r,t in zip(A,b)]
    for i in range(len(M)):
        j=next(j for j in range(i,len(M)) if M[j][i])
        M[i],M[j]=M[j],M[i]
        s=M[i][i];M[i]=[x/s for x in M[i]]
        for j in range(len(M)):
            if j==i:continue
            s=M[j][i];M[j]=[x-s*y for x,y in zip(M[j],M[i])]
    return [r[-1] for r in M]


def main():
    rng=random.Random(715);ct=Counter()
    for _ in range(100):
        m=rng.randint(1,3);V=[a for a in product(range(4),repeat=m) if any(a)]
        S=rng.sample(V,rng.randint(1,min(4,len(V))))
        weights={a:Q(rng.randint(1,8),rng.randint(1,8)) for a in S}
        s=Q(rng.randint(0,8),10);budget=1-s
        r=tuple(Q(1,p) for p in (2,3,5)[:m]);h=tuple([min(Q(1),budget/(2*sum(weights.values())))]*m)
        L={a:monomial(r,a) for a in V};assert len(set(L.values()))==len(V)
        P=[Q(1)]
        for a in S:P=mul(P,mul([-L[a],Q(1)],[-L[a],Q(1)]))
        z=[tuple(x*y**k for x,y in zip(h,r)) for k in range(2*len(S)+1)]
        moment=lambda w,k:sum(v*monomial(z[k],a) for a,v in w.items())
        M=[moment(weights,k) for k in range(len(z))]
        assert all(0<=v<=budget for v in M)
        assert sum(c*v for c,v in zip(P,M))==0
        ct['normalized tests']+=len(z)
        for a in V:
            val=evaluate(P,L[a]);assert val>=0 and (val==0)==(a in S)
            ct['annihilator evaluations']+=1
        for _ in range(3):
            w=weights.copy();a=rng.choice(V);w[a]=w.get(a,Q(0))+Q(1,7)
            if a not in S:
                assert sum(c*moment(w,k) for k,c in enumerate(P))>0
                ct['outside support perturbations']+=1
            else:
                assert moment(w,0)!=M[0]
                ct['inside coefficient perturbations']+=1
        # Vandermonde recovery from first |S| moments (independent Gaussian elimination).
        mat=[[monomial(z[k],a) for a in S] for k in range(len(S))]
        assert solve(mat,M[:len(S)])==[weights[a] for a in S]
        ct['coefficient recovery checks']+=1
    print(dict(ct))
if __name__=='__main__':main()
