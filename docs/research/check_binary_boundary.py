"""C4.7: exhaustive labelled matchings, divided by instance factorials.
Independent of the path/cycle formula; finite checks, not a convergence oracle.
"""
from itertools import permutations, product
from collections import Counter
from fractions import Fraction as Q
from math import factorial


def connected_mass(A,B,C,D):
    # A,C unary counts; B,D binary counts; positive/negative respectively.
    left=[1]*A+[2]*B; right=[1]*C+[2]*D
    L=[i for i,r in enumerate(left) for _ in range(r)]
    R=[len(left)+i for i,r in enumerate(right) for _ in range(r)]
    assert len(L)==len(R)>0
    N=len(left)+len(right); count=0
    for perm in permutations(range(len(R))):
        par=list(range(N))
        def root(i):
            while par[i]!=i:i=par[i]
            return i
        for l,j in zip(L,perm):par[root(l)]=root(R[j])
        if all(root(i)==root(0) for i in range(N)):count+=1
    return Q(count, factorial(A)*factorial(B)*factorial(C)*factorial(D)),factorial(len(R))


def formula(A,B,C,D):
    if A==C==0 and B==D>0:return Q(4**B,2*B)
    if A==C==1 and B==D:return Q(4**B)
    if A==0 and C==2 and B==D+1:return Q(4**D)
    if A==2 and C==0 and D==B+1:return Q(4**B)
    return Q(0)


def main():
    ct=Counter()
    for A,B,C,D in product(range(5), repeat=4):
        e=A+2*B
        if e!=C+2*D or not 1<=e<=8:continue
        # Exhaust all connected path/cycle inventories, and all other
        # degree inventories with <=6 edges (should have zero mass).
        if e>6 and A+C not in (0,2):continue
        a,k=connected_mass(A,B,C,D);b=formula(A,B,C,D)
        assert a==b,(A,B,C,D,a,b)
        ct['inventory comparisons']+=1;ct['labelled matchings examined']+=k
        ct['nonzero connected inventories']+=bool(a)
        if a:print((A,B,C,D),a)
    # Exact rational checks of aggregation of multiple source indices.
    # The ordered positions of each path or rooted cycle are independent
    # choices of weights, and expansion agrees with the aggregate weight.
    for n in range(1,5):
        p=(Q(1,3),Q(2,5));t=(Q(1,7),Q(3,8))
        def mul(xs):
            z=Q(1)
            for x in xs:z*=x
            return z
        total=sum((mul(x)*mul(y) for x in product(p,repeat=n) for y in product(t,repeat=n)),Q(0))
        assert total==sum(p)**n*sum(t)**n
        ct['weight aggregation comparisons']+=1
    # Finite families of subcritical probes necessarily have positive slack.
    for v in (Q(1,3),Q(1),Q(7,2)):
        for N in range(2,22):
            bs=[(1-Q(1,n))/(4*v) for n in range(2,N+1)]
            w=(v+1/(4*max(bs)))/2
            assert w>v and all(4*w*b<1 for b in bs)
            # A later rational probe separates the enlarged point.
            n=next(n for n in range(N+1,1000) if 4*w*(1-Q(1,n))/(4*v)>=1)
            assert 4*v*(1-Q(1,n))/(4*v)<1
            ct['strict threshold separation controls']+=1
    print(dict(ct))

if __name__=='__main__':main()
