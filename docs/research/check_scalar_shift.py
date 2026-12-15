"""Finite exact-arithmetic checks for C4.14; not a universal execution solver."""
from fractions import Fraction as F
from math import comb
from collections import Counter, defaultdict
from itertools import product
import random


def mul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r


def power(a,n):
    r=[F(1)]
    for _ in range(n):r=mul(r,a)
    return r


def evaluate(a,x):
    r=F(0)
    for c in reversed(a):r=r*x+c
    return r


def mul2(a,b):
    r=defaultdict(F)
    for (i,j),x in a.items():
        for (k,l),y in b.items():r[i+k,j+l]+=x*y
    return dict(r)


def ev2(a,x,y):return sum(c*x**i*y**j for (i,j),c in a.items())


def mul3(a,b):
    r=defaultdict(F)
    for x,u in a.items():
        for y,v in b.items():r[tuple(i+j for i,j in zip(x,y))]+=u*v
    return {a:c for a,c in r.items() if c}


def solve3(cols,b):
    M=[[c[i] for c in cols]+[b[i]] for i in range(3)]
    for i in range(3):
        j=next(j for j in range(i,3) if M[j][i]);M[i],M[j]=M[j],M[i]
        v=M[i][i];M[i]=[x/v for x in M[i]]
        for j in range(3):
            if j!=i:
                v=M[j][i];M[j]=[x-v*y for x,y in zip(M[j],M[i])]
    return [row[-1] for row in M]


def ev3(poly,w):return sum(c*w[0]**a[0]*w[1]**a[1]*w[2]**a[2] for a,c in poly.items())


def three_test_certificate(coeff,G,s,ct):
    zero=(0,0,0);P={zero:F(1)}
    for g in G:
        Q=defaultdict(F)
        for i in range(3):
            e=tuple(int(j==i) for j in range(3));e2=tuple(2*x for x in e)
            Q[zero]+=g[i]**2;Q[e]-=2*g[i];Q[e2]+=1
        P=mul3(P,Q)
    S={a:F(1) for a in P};basis=[zero,(1,0,0),(3,0,0)]
    cols=[tuple(ev3({a:F(1)},g) for g in G) for a in basis]
    corrections=solve3(cols,[ev3(S,g) for g in G])
    for a,c in zip(basis,corrections):S[a]=S.get(a,F(0))-c
    assert all(ev3(S,g)==0 for g in G)
    eta=min([F(1)]+[coeff[a]/(-2*c) for a,c in S.items() if c<0])
    Q=coeff.copy()
    for a,c in S.items():Q[a]=Q.get(a,F(0))+eta*c
    assert all(Q[a]>0 for a in set(P)|set(coeff))
    eps=min([F(1)]+[Q[a]/(-2*c) for a,c in P.items() if c<0])
    R=Q.copy()
    for a,c in P.items():R[a]+=eps*c
    assert all(c>=0 for c in R.values())
    for g,t in zip(G,s):
        assert t+ev3(Q,g)==t+ev3(R,g)==1
        ct['three-test certificate normalizations']+=2
    for w in product(sorted({F(0),F(1),*(g[0] for g in G),*(g[2] for g in G)}),repeat=3):
        v=ev3(P,w);assert v>=0 and (v==0)==(w in G)
        assert ev3(R,w)-ev3(Q,w)==eps*v
        ct['annihilator comparisons']+=1
    print('certificate supports:',len(Q),len(R))


def main():
    ct=Counter();rng=random.Random(718)
    lam=F(1,4096);b=F(1,4)
    v=lambda z:(F(1),F(z),F(z*z))
    f=lambda z:(z-1)*(z-16)
    K=-2*F(f(4096),f(8))
    D=tuple(2*x+K*y for x,y in zip(v(4096),v(8)))
    A1=(D[1]-D[0])/15;A0=D[0]-A1
    assert D==tuple(A0*x+A1*y for x,y in zip(v(1),v(16)))
    delta=min(b/(2*(1+abs(A0))),lam/(2*(1+abs(A1))))
    coeff={(0,0,0):b-delta*A0,(1,0,0):(lam-delta*A1)/lam,
           (3,0,0):delta/lam**3,(0,3,0):delta/lam**3,(0,0,3):delta*K*512}
    assert all(c>0 for c in coeff.values())
    for j in range(3):
        t=lam*16**j;c=F(2**j,8);s=1-b-t
        assert c**4==t and s>=0
        assert s+sum(w*t**(i+k)*c**l for (i,k,l),w in coeff.items())==1
        ct['original normalizations']+=1
    G=[(lam*16**j,lam*16**j,F(2**j,8)) for j in range(3)]
    three_test_certificate(coeff,G,[1-b-g[0] for g in G],ct)
    # Exposed face: scaled columns evaluated directly at three generators.
    for a,d,c in product(range(9),repeat=3):
        col=[(lam*16**j)**(a+d)*F(2**j,8)**c for j in range(3)]
        gap=256*col[0]-32*col[1]+col[2]
        assert gap>=0 and (gap==0)==(4*a+4*d+c==4)
        ct['face comparisons']+=1
    # H_N truncated (1-t)^(-1/4), F_N=1-(1-t) H_N^4.
    for N in range(1,13):
        H=[F(1)]
        for j in range(1,N+1):H.append(H[-1]*F(4*j-3,4*j))
        Fp=[-x for x in mul([1,-1],power(H,4))];Fp[0]+=1
        assert all(c==0 for c in Fp[:N+1]) and all(c>0 for c in Fp[N+1:])
        der=[j*Fp[j] for j in range(1,len(Fp))]
        assert der==[F(0)]*N+[c*(4*N+1)*H[-1] for c in power(H,3)]
        ct['positive polynomial identities']+=1
        for _ in range(25):
            x=F(rng.randrange(21),20);y=F(rng.randrange(21),20)*(1-x);z=1-x-y
            assert evaluate(Fp,x+y)+z*evaluate(H,x+y)**4==1
            ct['simplex identities']+=1
        # At most floor((N+1)/2) nonzero rays. Squared vanishing polynomial,
        # homogenized to degree N+1; positivity survives a small perturbation.
        for _ in range(5):
            r=rng.randrange((N+1)//2+1);probes=[]
            P={(0,0):F(1)}
            for _ in range(r):
                x=F(rng.randrange(1,20),20);y=(1-x)*F(rng.randrange(1,20),20)
                probes.append((x,y));p={(1,0):y,(0,1):-x};P=mul2(P,mul2(p,p))
            for _ in range(N+1-2*r):P=mul2(P,{(1,0):F(1),(0,1):F(1)})
            base={(i,d-i):Fp[d]*comb(d,i) for d in range(N+1,4*N+2) for i in range(d+1)}
            eps=min([F(1)]+[base[a]/(-2*c) for a,c in P.items() if c<0])
            changed=base.copy()
            for a,c in P.items():changed[a]+=eps*c
            assert all(c>=0 for c in changed.values())
            for x,y in probes+[(F(0),F(0))]:
                assert ev2(changed,x,y)+(1-x-y)*evaluate(H,x+y)**4==1
                ct['finite probe matches']+=1
            # Choose a positive direction not among finitely many roots.
            x=next(F(j,100) for j in range(1,50) if ev2(P,F(j,100),F(1,2)-F(j,100))>0)
            y=F(1,2)-x
            assert ev2(changed,x,y)+(1-x-y)*evaluate(H,x+y)**4>1
            ct['separating perturbations']+=1
    print('K, A0, A1, delta:',K,A0,A1,delta)
    print('normalizing coefficients:',coeff)
    print(dict(ct))


if __name__=='__main__':main()
