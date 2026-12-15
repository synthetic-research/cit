"""Audit small native labelled matchings; finite controls, not a proof."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import factorial, prod
from collections import Counter


def mass(P,T,ct):
    # P,T are lists of (count, tuple of head labels, rational weight).
    clauses=[(side,heads) for side,group in enumerate((P,T))
             for n,heads,w in group for _ in range(n)]
    N=len(clauses)
    if not N:return Q(0)
    L={h:[] for h in 'abc'};R={h:[] for h in 'abc'}
    for v,(side,heads) in enumerate(clauses):
        for i,h in enumerate(heads):(R if side else L)[h].append((v,i))
    if any(len(L[h])!=len(R[h]) for h in L):return Q(0)
    count=0
    for choices in product(*(permutations(R[h]) for h in L)):
        par=list(range(N))
        def root(i):
            while par[i]!=i:i=par[i]
            return i
        for h,perm in zip(L,choices):
            for (a,_),(b,_) in zip(L[h],perm):par[root(a)]=root(b)
        count+=all(root(i)==root(0) for i in range(N));ct['labelled matchings']+=1
    return Q(count,prod(factorial(n) for n,_,_ in P+T))*prod(w**n for n,_,w in P+T)


def branching(ct):
    nmax=3;k=2;q0,q1,q2,r1,r2=map(Q,['1/3','1/5','1/7','2/3','1/4'])
    def const(x):return [x]+[Q(0)]*nmax
    def add(a,b):return [x+y for x,y in zip(a,b)]
    def scale(a,x):return [x*y for y in a]
    def mul(a,b):return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(nmax+1)]
    def shift(a):return [Q(0)]+a[:-1]
    def F(t):return add(add(const(q0),scale(t,q1)),scale(mul(t,t),q2))
    t=const(0)
    for _ in range(nmax):t=shift(mul(F(t),F(t)))
    L=shift(scale(mul(F(t),add(const(q1),scale(t,2*q2))),k))
    out=add(scale(t,r1),scale(mul(t,t),r2));power=const(1)
    for j in range(1,nmax+1):power=mul(power,L);out=add(out,scale(power,Q(1,j)))
    for n in range(1,nmax+1):
        a=Q(0)
        for j0,j1,j2 in product(range(2*n+1),repeat=3):
            if j0+j1+j2!=2*n:continue
            for h1,h2 in [(0,0),(1,0),(0,1)]:
                if j1+2*j2+h1+2*h2!=n:continue
                a+=mass([(n,'abb',Q(1))],[(j0,'b',q0),(j1,'ba',q1),(j2,'baa',q2),(h1,'a',r1),(h2,'aa',r2)],ct)
                ct['branching inventories']+=1
        assert a==out[n],(n,a,out[n]);ct['branching coefficient comparisons']+=1
        print('branching',n,a)


def quartic(ct):
    weights=list(map(Q,['1/3','2/5','3/7']));x,y,z=map(Q,['1/5','1/4','11/20'])
    for n0,n1,n2 in product(range(5),repeat=3):
        if n0+n1+n2!=4 or n2>2:continue
        actual=mass([(n0,'c',weights[0]),(n1,'ac',weights[1]),(n2,'bbc',weights[2])],[(1,'cccc',z),(n1,'a',x),(2*n2,'b',y)],ct)
        expected=z*Q(factorial(4),factorial(n0)*factorial(n1)*factorial(n2))*weights[0]**n0*(weights[1]*x)**n1*(weights[2]*y*y)**n2
        assert actual==expected;ct['quartic coefficient comparisons']+=1
    for a,b in product(range(4),repeat=2):
        if a+b==0:continue
        actual=mass([(1,'a'*a+'b'*b,Q(2,7))],[(a,'a',x),(b,'b',y)],ct)
        assert actual==Q(2,7)*x**a*y**b;ct['unary leaf comparisons']+=1


if __name__=='__main__':
    ct=Counter();branching(ct);quartic(ct);print(dict(ct))
