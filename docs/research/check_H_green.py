"""D27: maximal groups of flows and central idempotent anchors.
Finite checks using the existing D23 and D25 scripts.
"""
from check_H_symbolic_boundary import V,P,ren,canon,mgu,ht,vars,iv,ip,table,symbolic
from check_H_flow_burnside import ID,flow,mul,diag,powers
from itertools import permutations,product
from collections import Counter
import random

def subst(t,s):
    return s.get(t,t) if iv(t) else P(subst(t[1],s),subst(t[2],s)) if ip(t) else t

def units(e):
    a,b=e;shared=sorted(vars(a)&vars(b),key=repr)
    return {flow(a,subst(b,dict(zip(shared,perm)))) for perm in permutations(shared)}

def joint_candidates(e):
    # All pairs with the same individual projection alpha-classes.
    from itertools import combinations
    a,b=ren(e[0],0),ren(e[1],1);X=sorted(vars(a),key=repr);Y=sorted(vars(b),key=repr)
    for n in range(min(len(X),len(Y))+1):
        for xs in combinations(X,n):
            for ys in permutations(Y,n):yield flow(a,subst(b,dict(zip(ys,xs))))

def omega(f):
    if diag(f) is None:return None
    E=[x for x in powers(f)-{ID} if mul(x,x)==x]
    if not E:
        assert ID in powers(f) and mul(f,ID)==f
        # powers() includes the adjoined ID, so explicitly locate positive idempotent.
        x=f
        while mul(x,x)!=x:x=mul(x,f)
        return x
    assert len(E)==1
    return E[0]

def check_group(e,ct):
    assert e is not None and mul(e,e)==e
    G=units(e);C=list(set(joint_candidates(e)))
    for f in C:
        # Direct test for a unit with identity e among fixed-projection candidates.
        direct=mul(e,f)==f==mul(f,e) and any(mul(f,g)==e==mul(g,f) and mul(e,g)==g==mul(g,e) for g in C)
        assert direct==(f in G),(e,f,direct,G)
        ct['unit candidate comparisons']+=1
    for f,g in product(G,repeat=2):
        assert mul(f,g) in G;ct['group multiplication checks']+=1
    for f in G:
        assert diag(f) is not None
        assert mul(e,f)==f==mul(f,e)
        assert any(mul(f,g)==e==mul(g,f) for g in G)
    ct['idempotents checked']+=1;ct['max group size']=max(ct['max group size'],len(G))

def closure(F,cap=500):
    S=set(F);Q=list(S)
    for a in Q:
        for b in F:
            c=mul(a,b)
            if c is None:return 'zero',S
            if c not in S:S.add(c);Q.append(c)
            if len(Q)>cap:return 'cutoff',S
    return 'finite',S

def check_finite_green(F,S,ct):
    T=S|{ID};R={f:{mul(f,g) for g in T} for f in S};L={f:{mul(g,f) for g in T} for f in S}
    J={f:{mul(mul(a,f),b) for a,b in product(T,repeat=2)} for f in S}
    E={f for f in S if mul(f,f)==f}
    for f,g in product(S,repeat=2):
        if R[f]==R[g]:assert canon(f[0])==canon(g[0])
        if L[f]==L[g]:assert canon(f[1])==canon(g[1])
        if J[f]==J[mul(f,g)]:assert R[f]==R[mul(f,g)]
        if J[g]==J[mul(f,g)]:assert L[g]==L[mul(f,g)]
        ct['Green/stability pair checks']+=1
    for e in E:
        assert {f for f in S if R[f]==R[e] and L[f]==L[e]}==units(e)&S
        ct['finite H-group checks']+=1
    assert max(ht(f[0]) for f in S)==max(ht(e[0]) for e in E)
    assert max(ht(f[1]) for f in S)==max(ht(e[1]) for e in E)
    C=[[('a',0,a),('a',1,b)] for a,b in F];R0=table(C);d=max(map(diag,S))
    assert symbolic(C,R0,d)[0]
    if d:assert not symbolic(C,R0,d-1)[0]
    ct['exact native optimum checks']+=1

def central(F):
    E=[omega(f) for f in F]
    if None in E:return 'bad generator',None
    if any(mul(e,f)!=mul(f,e) for e,f in product(E,F)):return 'unknown',None
    e=ID
    for g in E:e=mul(e,g)
    if e is None:return 'zero anchor',None
    assert mul(e,e)==e
    assert all(mul(e,g)==e==mul(g,e) for g in E)
    return 'anchor',e

def main():
    rng=random.Random(696);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.6 else rng.choice([V('x'),V('y'),V('z'),'c','d'])
    E=set()
    for _ in range(400):
        f=flow(term(2),term(2));e=omega(f)
        if e is not None:E.add(e)
    # Nontrivial shared keys, repeated leaves and independent private variables.
    x,y,z,u,v=map(V,'xyzuv')
    E|={flow(P(x,P(y,z)),P(x,P(y,z))),flow(P(x,P(y,u)),P(x,P(y,v))),flow(P(x,P(x,y)),P(x,P(x,y))),flow(P(x,'c'),P(x,'c')),flow(x,y)}
    for e in sorted(E,key=repr):check_group(e,ct)
    for _ in range(250):
        F=[flow(term(1),term(1)) for _ in range(rng.randrange(1,4))];k,e=central(F);ct[k]+=1
        if k=='anchor':
            s,S=closure(F);assert s=='finite'
            for a in S:
                assert max(ht(a[0]),ht(a[1]))<=max(map(ht,e))
                assert mul(e,a) in units(e)
                assert diag(a) is not None
                ct['anchored products checked']+=1
            ct['max anchored closure']=max(ct['max anchored closure'],len(S))
            check_finite_green(F,S,ct)
    # Noncommuting permutation generators, central identity.
    a=P(x,P(y,z));F=[flow(a,P(y,P(x,z))),flow(a,P(y,P(z,x)))];k,e=central(F);assert k=='anchor';s,S=closure(F);assert s=='finite' and len(S)==6
    assert len(units(e))==6
    # Commuting idempotent powers can have zero product; never a positive verdict.
    k,e=central([flow('c','c'),flow('d','d')]);assert k=='zero anchor'
    # Common diagonal is NOT necessary for finite closure, as D25's resets.
    F=[flow(x,'c'),flow(x,'d')];assert central(F)[0]=='unknown';assert closure(F)[0]=='finite'
    print(dict(ct));print('noncommuting S3, zero anchor and finite distinct resets controls passed')
if __name__=='__main__':main()
