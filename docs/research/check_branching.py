from fractions import Fraction as Q
from itertools import product,permutations
from math import factorial
from collections import Counter
# U: one a input, k b outputs; test Q0, Q1: one b input, 0/1 a outputs.
# In a complete connected inventory with n U, n Q1 and (k-1)n Q0,
# there is a directed cycle with attached trees.
ct=Counter()
for k,n in [(2,1),(2,2),(2,3),(3,1),(3,2),(4,1)]:
    N=n+k*n; aa=list(range(n)); xa=list(range(n,n+n)); ub=[i for i in range(n) for _ in range(k)]; xb=list(range(n,N)); count=0
    for p in permutations(xa):
        for q in permutations(xb):
            par=list(range(N))
            def root(i):
                while par[i]!=i:i=par[i]
                return i
            for a,b in list(zip(aa,p))+list(zip(ub,q)):par[root(a)]=root(b)
            count+=all(root(i)==root(0) for i in range(N));ct['labelled matchings']+=1
    mass=Q(count,factorial(n)**2*factorial((k-1)*n))
    def mul(a,b):return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(n+1)]
    def powp(a,k):
        b=[1]+[0]*n
        for _ in range(k):b=mul(a,b)
        return b
    T=[0]*(n+1)
    for _ in range(n):T=[0]+powp([1]+T[1:],k)[:n]
    L=[0]+[k*x for x in powp([1]+T[1:],k-1)[:n]]
    ans=sum(Q(powp(L,j)[n],j) for j in range(1,n+1))
    assert mass==ans,(k,n,mass,ans)
    print(k,n,mass);ct['inventory comparisons']+=1
# For linear offspring test critical iff q1=1/k when total mass 1.
for k in range(2,21):
    for den in range(2,21):
        for a in range(den+1):
            q=Q(a,den);H=lambda t:(1-q+q*t)**k
            if k*q<=1:
                assert all(H(Q(i,20))>=Q(i,20) for i in range(20))
            else:
                h=Q(1,2)
                while H(1-h)>=1-h:h/=2
                assert H(1-h)<1-h
            ct['criticality controls']+=1
print(dict(ct))
