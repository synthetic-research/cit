"""C4.4 finite checks: shift compatibility, labelled gluing, colour bounds.
Needs check_H_frames.py from D31 on PYTHONPATH. No universal oracle.
"""
from check_H_frames import V,P,ip,ren,quotient
from itertools import product,permutations
from collections import Counter,defaultdict
from fractions import Fraction
import random

def ground(n):
    t='nil'
    for _ in range(n):t=P('nil',t)
    return t

def q(i,j):return P(ground(i),ground(j))
def generalized(t,rng):
    if rng.random()<.35:return V('same-ground',t)
    return P(generalized(t[1],rng),generalized(t[2],rng)) if ip(t) else t

def binary(k):
    x,y,z=[V(k,l) for l in 'xyz'];return P(x,y),P(y,z)

def glue(a,b,As,B):
    # As: s source-clause choices of arity r; B: fixed arity s.
    s,r=len(As),len(As[0]);assert len(B)==s
    T={};E=[];G=defaultdict(set)
    for i,A in enumerate(As):
        for j,t in enumerate(A):T[('L',i),j]=ren(t,('L',i))
    for j in range(r):
        for i,t in enumerate(B):T[('R',j),i]=ren(t,('R',j))
    for i,j in product(range(s),range(r)):
        k=('test',i,j);T[k,0],T[k,1]=binary(k)
        E.extend([((('L',i),j),(k,0)),((('R',j),i),(k,1))])
    assert Counter(v for e in E for v in e)==Counter(T.keys())
    for u,v in E:G[u[0]].add(v[0]);G[v[0]].add(u[0])
    todo=[next(iter(G))];seen=set(todo)
    for u in todo:
        for v in G[u]-seen:seen.add(v);todo.append(v)
    assert len(seen)==s+r+s*r
    assert quotient(T.values(),[(T[u],T[v]) for u,v in E]) is not None
    # An isomorphism preserves binary test endpoint roles and local positions.
    # Thus any bijections of L and R preserving the wiring must be identities.
    return s*r

def main():
    rng=random.Random(710);ct=Counter();arcs=[(i,j) for i in range(8) for j in range(i+1,8)]
    for (i,j),(k,l) in product(arcs,repeat=2):
        A,B=q(i,j),q(k,l);x,y=binary('pair');ok=quotient([A,B,x,y],[(A,x),(B,y)]) is not None
        assert ok==(j==k);ct['ordered shift compatibility comparisons']+=1
    for r,s in product(range(1,7),repeat=2):
        for _ in range(5):
            i,j,k=sorted(rng.sample(range(8),3));a,b=q(i,j),q(j,k)
            As=[[generalized(a,rng) for _ in range(r)] for _ in range(s)];B=[generalized(b,rng) for _ in range(s)]
            for D,t in [(D,a) for D in As]+[(B,b)]:
                assert quotient(D+[t],[(u,t) for u in D]) is not None;ct['homogeneous checks']+=1
            ct['binary instances']+=glue(a,b,As,B);ct['mixed witnesses']+=1
    # Check position-preserving permutations of the standard layout, and
    # finite sums over source choices (two possible distinct centre indices).
    for r,s in product(range(1,5),repeat=2):
        wiring={(i,j,j,i) for i,j in product(range(s),range(r))}
        for L,R in product(permutations(range(s)),permutations(range(r))):
            # (left instance, left port, right instance, right port)
            mapped={(L[i],p,R[j],q) for i,p,j,q in wiring}
            ok=mapped==wiring
            assert ok==(L==tuple(range(s)) and R==tuple(range(r)))
            ct['layout permutations checked']+=1
        w=[Fraction(1,3),Fraction(2,5)];v=Fraction(3,7)
        mass=sum((product_weights(a,w)*v**r for a in product(range(2),repeat=s)),Fraction(0))
        assert mass==sum(w)**s*v**r;ct['weight identity checks']+=1
    for n in range(2,65):
        C={(i,j):(i^j).bit_length()-1 for i in range(n) for j in range(i+1,n)}
        assert len(set(C.values()))==(n-1).bit_length()
        for i,j,k in ((i,j,k) for i in range(n) for j in range(i+1,n) for k in range(j+1,n)):
            assert C[i,j]!=C[j,k];ct['shift colouring edge checks']+=1
        S=[{C[i,j] for j in range(i+1,n)} for i in range(n)]
        assert len({frozenset(x) for x in S})==n;ct['finite colouring controls']+=1
    print(dict(ct))

def product_weights(a,w):
    p=Fraction(1)
    for i in a:p*=w[i]
    return p
if __name__=='__main__':main()
