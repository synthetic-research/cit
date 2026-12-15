"""D29: relative compatibility covers and mixed-side elimination.
Finite checks only; imports independent term-quotient unification from D23.
"""
from check_H_symbolic_boundary import V,P,iv,ip,vars,ht,ren,canon,mgu,table,symbolic
from check_H_flow_burnside import ID,flow,mul,diag
from check_H_anchor_cover import cover,compatible,spine,leaves,closure
from collections import Counter
from itertools import product
import random


def subst(t,s):
    return s.get(t,t) if iv(t) else P(subst(t[1],s),subst(t[2],s)) if ip(t) else t


def relative(A,anchors):
    """Bound over all refinements of A separately compatible with anchors.
    Returns ('empty',None,{}) on incompatible base, ('infinite',None,data)
    if some variable has an escape ray, or ('finite',bound,data)."""
    X=sorted(vars(A),key=repr)
    images={x:[] for x in X}
    for R in anchors:
        u=mgu([(ren(A,0),ren(R,1))])
        if u is None:return 'empty',None,{}
        for x in X:images[x].append(canon(u(ren(x,0))))
    data={x:(cover(Q),Q) for x,Q in images.items()}
    if any(b is None for ((b,r),Q) in data.values()):return 'infinite',None,data
    h=max([ht(A)]+[len(w)+data[x][0][0] for w,x in leaves(A) if iv(x)])
    return 'finite',h,data


def bounded_test(A,anchors,ct,rng,term):
    status,h,D=relative(A,anchors)
    ct['relative '+status]+=1
    if status=='empty':
        assert not all(compatible(A,R) for R in anchors)
        return
    assert all(compatible(A,R) for R in anchors)
    attained=ht(A)
    for x,((b,ray),images) in D.items():
        L=max(map(ht,images),default=0)
        for n in range(L+1):
            for w in map(''.join,product('01',repeat=n)):
                B=subst(A,{x:ren(spine(w),'fresh')})
                direct=all(compatible(B,R) for R in anchors)
                expected=all(compatible(spine(w),Q) for Q in images)
                assert direct==expected,(A,anchors,x,w)
                if direct:attained=max(attained,ht(B))
                ct['relative spine comparisons']+=1
        if b is None:
            B=subst(A,{x:ren(spine(ray+'010101'),'fresh')})
            assert all(compatible(B,R) for R in anchors)
            ct['long escape controls']+=1
    if h is not None:
        assert attained==h,(A,anchors,h,attained)
        ct['sharp finite bounds']+=1
    for _ in range(8):
        B=subst(A,{x:ren(term(2),'refinement') for x in D})
        # Same namespace permits sharing across distinct base variables.
        ok=all(compatible(B,R) for R in anchors)
        if ok and h is not None:assert ht(B)<=h
        ct['arbitrary refinement comparisons']+=1


def local_bounds(F,anchors):
    ranges=[f[1] for f in anchors];domains=[f[0] for f in anchors]
    return [(relative(a,ranges)[:2],relative(b,domains)[:2]) for a,b in F]


def eliminate_check(F,S,ct):
    # Validate the hypothesis/conclusion of the deletion criterion for every
    # covered generator. Finite closures here serve as an independent oracle.
    bounds=local_bounds(F,S)
    for i,f in enumerate(F):
        (d,b),(r,c)=bounds[i]
        assert d!='empty' and r!='empty'
        if d=='finite':
            assert all(ht(mul(f,s)[0])<=b for s in S|{ID})
            ct['domain-tail bounds']+=1
        if r=='finite':
            assert all(ht(mul(s,f)[1])<=c for s in S|{ID})
            ct['range-head bounds']+=1
    if all(d[0]=='finite' or r[0]=='finite' for d,r in bounds):
        ct['mixed certificates']+=1
        # Explicitly reconstruct the one-sided domain/range sets from the
        # residual products and the corresponding finite local tail/head sets.
        # No need to enumerate all possible height-b patterns in this test.
        G=list(F)
        for i in reversed(range(len(F))):
            f=G[-1];H=G[:-1];status,T=closure(G);assert status=='finite'
            if H:status,U=closure(H);assert status=='finite'
            else:U=set()
            U=U|{ID}
            (d,b),(r,c)=bounds[i]
            if d=='finite':
                Q={canon(mul(f,s)[0]) for s in T|{ID}}
                derived={canon(p[0]) for p in U-{ID}}
                for p,q in product(U,Q):
                    z=mul(p,flow(q,V('private')));assert z is not None
                    derived.add(canon(z[0]))
                assert derived=={canon(p[0]) for p in T}
            else:
                Q={canon(mul(s,f)[1]) for s in T|{ID}}
                derived={canon(p[1]) for p in U-{ID}}
                for q,p in product(Q,U):
                    z=mul(flow(V('private'),q),p);assert z is not None
                    derived.add(canon(z[1]))
                assert derived=={canon(p[1]) for p in T}
            G=H;ct['exact deletion projection checks']+=1


def main():
    rng=random.Random(698);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.63 else rng.choice([V('x'),V('y'),'c','d'])
    for _ in range(500):
        A=term(2);R=[term(2) for _ in range(rng.randrange(1,5))]
        bounded_test(A,R,ct,rng,term)
    # Bias half the additional bases toward repeated variables; use anchors
    # known compatible individually, to exercise the nonempty case.
    for _ in range(200):
        A=P(V('x'),V('x')) if rng.random()<.5 else P(P(V('x'),V('x')),V('y'))
        R=[]
        while len(R)<3:
            a=term(2)
            if compatible(A,a):R.append(a)
        bounded_test(A,R,ct,rng,term)
    for _ in range(250):
        F=[flow(term(1),term(1)) for _ in range(rng.randrange(1,4))]
        status,S=closure(F);ct['closure '+status]+=1
        if status=='finite':eliminate_check(F,S,ct)
    x,y,z,u,v,w,a,b,r,s=map(V,'xyzuvwabrs')
    F=[flow(P(P('c',a),P(x,x)),P(P(b,'c'),P(u,'c'))),
       flow(P(P('d',a),P(v,w)),P(P(b,'d'),P(y,y))),
       flow(P(P('c',a),P(z,'c')),P(P(b,'c'),P(r,s)))]
    status,S=closure(F);assert status=='finite' and len(S)==9
    assert all(diag(f) is not None for f in S)
    assert all(vars(a) and vars(b) and not(vars(a)&vars(b)) for a,b in S)
    assert cover([f[0] for f in S])[0] is None and cover([f[1] for f in S])[0] is None
    B=local_bounds(F,F)
    assert B==[(('finite',2),('finite',2)),(('infinite',None),('finite',2)),(('finite',2),('infinite',None))],B
    eliminate_check(F,S,ct)
    C=[[('a',0,a),('a',1,b)] for a,b in F];R=table(C)
    assert symbolic(C,R,2)[0] and not symbolic(C,R,1)[0]
    print('mixed relative-cover control:',B,'9 products; exact H_2; both global covers absent')
    # Nonperiodic family: local bounds are not a substitute for periodicity.
    F=[flow(x,P(x,'c'))];assert local_bounds(F,F)[0][0][0]=='infinite'
    print(dict(ct))


if __name__=='__main__':main()
