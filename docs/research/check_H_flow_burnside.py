"""D25: finite cyclic powers and sufficient finite flow closure tests.
Uses D23's MGU and an independent term quotient. No general Burnside solver.
"""
from check_H_symbolic_boundary import V,P,ren,canon,mgu,ht,quotient_height,table,symbolic
from itertools import product
from collections import Counter,deque
import random

ID=(V(0),V(0))
def flow(a,b):
    t=canon(P(a,b));return t[1],t[2]
def mul(f,g):
    if f is None or g is None:return None
    a,b=[ren(t,0) for t in f];c,d=[ren(t,1) for t in g]
    u=mgu([(b,c)])
    return None if u is None else flow(u(a),u(d))
def diag(f):
    if f is None:return None
    a,b=f;u=mgu([(a,b)])
    return None if u is None else ht(u(a))
def evalword(word,close=False):
    if not word:return 0
    a=[tuple(ren(t,i) for t in f) for i,f in enumerate(word)]
    E=[(x[1],y[0]) for x,y in zip(a,a[1:])]
    if close:E.append((a[-1][1],a[0][0]))
    if quotient_height([t for pair in a for t in pair],E) is None:return None
    return quotient_height([a[0][0],a[-1][1]],E)
def shared(F):
    if None in F:return None
    T=V('T');E=[]
    for i,(a,b) in enumerate(sorted(F,key=repr)):
        E.extend([(T,ren(a,i)),(T,ren(b,i))])
    u=mgu(E);return None if u is None else ht(u(T))
def powers(f):
    assert diag(f) is not None
    d=diag(f);seen={ID};x=f
    while x not in seen:
        assert x is not None and max(map(ht,x))<=d
        seen.add(x);x=mul(x,f)
    return seen

def star(F):
    # 'unknown' is not a negative H verdict.  'bad' means a diagonal failure.
    F=set(F)
    if any(diag(f) is None for f in F):return 'bad',None
    d=shared(F)
    if d is not None:
        S={ID};Q=[ID]
        for a in Q:
            for b in F:
                c=mul(a,b);assert c is not None and max(map(ht,c))<=d
                if c not in S:S.add(c);Q.append(c)
        return 'shared',S
    if any(mul(f,g)!=mul(g,f) for f,g in product(F,repeat=2)):return 'unknown',None
    S={ID}
    for f in F:S={mul(a,b) for a,b in product(S,powers(f))}
    return 'commuting',S

def eliminate(n,edges):
    # All paths, including identity. Keep zero as a legitimate failed product.
    A={(i,j):({ID} if i==j else set()) for i,j in product(range(n),repeat=2)}
    for i,j,f in edges:A[i,j].add(f)
    for k in range(n):
        status,S=star(A[k,k])
        if S is None:return status,None
        A={(i,j):A[i,j]|{mul(mul(a,b),c) for a,b,c in product(A[i,k],S,A[k,j])} for i,j in A}
    return 'finite',A

def bfs(n,edges,cap=2500):
    A={(i,j):({ID} if i==j else set()) for i,j in product(range(n),repeat=2)}
    for i in range(n):
        Q=[(i,ID)]
        for j,a in Q:
            for u,v,f in edges:
                if j!=u:continue
                b=mul(a,f)
                if b not in A[i,v]:A[i,v].add(b);Q.append((v,b))
            if len(Q)>cap:return None
    return A

def native(F):return [[('a',0,a),('a',1,b)] for a,b in F]
def test_native(F,ct):
    C=native(F);R=table(C)
    if any(len(R[i,0])!=len(F) or len(R[i,1])!=len(F) for i in range(len(F))):
        ct['incomplete table skipped']+=1;return
    status,S=star(F);ct['native '+status]+=1
    if S is None:return
    # Every positive product and its diagonal status checked by explicit words.
    # Powers in star include identity, which is harmless for the height maximum.
    for k in range(1,5):
        for word in product(F,repeat=k):
            f=ID
            for g in word:f=mul(f,g)
            assert f in S
            assert (None if f is None else max(map(ht,f)))==evalword(word)
            assert diag(f)==evalword(word,True)
            ct['word comparisons']+=1
    if any(diag(f) is None for f in S):
        ct['finite negative native']+=1;return
    # Marked edge heights of all cyclic words bounded by max diagonal height.
    # All roots on any path have bounded heights by composition and finite powers.
    d=max(map(diag,S));a=symbolic(C,R,d)
    assert a[0],(F,d,a)
    ct['finite positive native']+=1
    ct['largest exact native bound']=max(ct['largest exact native bound'],a[-1])

def main():
    rng=random.Random(694);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.60 else rng.choice([V('x'),V('y'),V('z'),'c','d'])
    for _ in range(500):
        f=flow(term(2),term(2));d=diag(f)
        assert d==evalword([f],True)
        if d is None:ct['non-diagonal generators']+=1;continue
        ct['diagonal generators']+=1;S=powers(f);ct['max power set']=max(ct['max power set'],len(S))
        a=ID
        for k in range(1,9):
            a=mul(a,f);assert a in S and diag(a)<=d
            assert max(map(ht,a))==evalword([f]*k)
            assert diag(a)==evalword([f]*k,True)
            ct['power comparisons']+=1
    # Deliberately small random binary native programmes.
    for _ in range(160):
        F=[flow(term(1),term(1)) for _ in range(rng.randrange(1,4))]
        test_native(F,ct)
    # Finite typed automata, independent path-worklist comparison whenever the
    # elimination criterion succeeds. No claim for unknown instances.
    for _ in range(160):
        n=rng.randrange(1,4);edges=[(rng.randrange(n),rng.randrange(n),flow(term(1),term(1))) for _ in range(rng.randrange(1,6))]
        status,A=eliminate(n,edges);ct['automaton '+status]+=1
        if A is not None:
            B=bfs(n,edges);assert B==A;ct['automaton exact closure']+=1
    x,y,z=V('x'),V('y'),V('z')
    # Two involutions, both individually diagonal, whose product is not.
    f=flow(P(x,P(y,z)),P(y,P(x,z)))
    g=flow(P(P(x,y),z),P(P(z,y),x))
    assert mul(f,f)==flow(*f) or mul(f,f)!=None # restricted identity, not global identity
    assert diag(f) is not None and diag(g) is not None and diag(mul(f,g)) is None
    assert all(len(v)==2 for v in table(native([f,g])).values())
    assert evalword([f,g],True) is None
    # Noncommuting swap/reset, common diagonal (c,c), all words finite.
    f=flow(P(x,y),P(y,x));g=flow(P(x,y),P('c',y));assert mul(f,g)!=mul(g,f)
    assert shared({f,g})==1
    test_native([f,g],ct)
    # Test commuting projections, regardless of common-point check.
    f=flow(P(x,y),P(x,z));g=flow(P(x,y),P(z,y));assert mul(f,g)==mul(g,f)
    test_native([f,g],ct)
    # Commuting case with no common point: two distinct constant-only identities
    # commute via zero; finite star must include zero.
    F=[flow('c','c'),flow('d','d')];status,S=star(F);assert status=='commuting' and None in S
    # Reset relations have no shared fixed term but every nonempty word has a diagonal.
    F=[flow(x,'c'),flow(x,'d')];assert shared(set(F)) is None and mul(*F)!=mul(*reversed(F))
    A=bfs(1,[(0,0,f) for f in F]);assert A[0,0]=={ID,*F}
    assert all(diag(f) is not None for f in A[0,0])
    # Bounded search for a nonzero repeated power without a diagonal.
    for _ in range(500):
        f=flow(term(1),term(1));x=f;seen=set()
        for k in range(8):
            if x is None:ct['power search zero']+=1;break
            if x in seen:assert diag(f) is not None;ct['power search repeat']+=1;break
            if max(map(ht,x))>8:ct['power search cutoff']+=1;break
            seen.add(x);x=mul(x,f)
        else:ct['power search cutoff']+=1
    print(dict(ct))
    print('involutions / noncommuting common fixed point / commuting resets / zero-product controls passed')
if __name__=='__main__':main()
