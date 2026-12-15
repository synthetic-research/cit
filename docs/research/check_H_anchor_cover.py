"""D28 finite compatibility-cover and deterministic anchor checks.
No unknown-bound solver; local finite algebra tests only.
"""
from check_H_symbolic_boundary import V,P,ren,canon,mgu,ht,vars,iv,ip,table,symbolic,quotient_height
from check_H_flow_burnside import ID,flow,mul,diag
from check_H_one_sided import domain_closure,states_bound,match
from itertools import product
from collections import Counter
import random

def leaves(t,w=''):
    return leaves(t[1],w+'0')+leaves(t[2],w+'1') if ip(t) else [(w,t)]
def compatible(a,b):
    a,b=ren(a,0),ren(b,1)
    return quotient_height([a,b],[(a,b)]) is not None

def cover(A):
    # Exact maximum height of any pattern separately compatible with every anchor,
    # or None if unbounded. Pair nodes are possible exactly at unblocked addresses.
    L=max(map(ht,A),default=0)
    blocked={w for t in A for w,x in leaves(t) if not iv(x)}
    frontier=[''];h=0
    for k in range(L+1):
        frontier=[w for w in frontier if not any(w.startswith(c) for c in blocked)]
        if not frontier:return h,None
        if k==L:return None,frontier[0]
        h=k+1;frontier=[w+b for w in frontier for b in '01']
    raise AssertionError

def spine(w):
    # require pair at w, all other variables distinct
    t=P(V('end',0),V('end',1))
    for i,b in reversed(list(enumerate(w))):
        z=V('sib',i);t=P(t,z) if b=='0' else P(z,t)
    return t

def ground(t):return 'nil' if iv(t) else P(ground(t[1]),ground(t[2])) if ip(t) else t

def closure(F,cap=80):
    S=set(F);Q=list(S)
    for f in Q:
        for g in F:
            h=mul(f,g)
            if h is None:return 'zero',S
            if max(map(ht,h))>4:return 'cutoff',S
            if h not in S:S.add(h);Q.append(h)
            if len(S)>cap:return 'cutoff',S
    return 'finite',S

def conditioned(e):
    # Ground input variables, leave private output variables untouched.
    def sub(t):return 'nil' if iv(t) and t in vars(e[0]) else P(sub(t[1]),sub(t[2])) if ip(t) else t
    return canon(sub(e[1]))

def step(Q,f):
    a,b=ren(f[0],0),ren(f[1],0);u=mgu([(ren(Q,1),a)])
    return None if u is None else canon(u(b))

def unary_closure(F,anchors,cap=200):
    S=set(anchors);Q=list(S)
    for a in Q:
        for f in F:
            b=step(a,f)
            if b is None:return 'zero',S
            if ht(b)>5:return 'cutoff',S
            if b not in S:S.add(b);Q.append(b)
            if len(S)>cap:return 'cutoff',S
    return 'finite',S

def transported_constants(F):
    # Bounded single-pass constant reachability. D26-style pump bound.
    L=max(ht(t) for f in F for t in f);rules=[];seed={}
    for i,(a,b) in enumerate(F):
        for p,x in leaves(b):
            if not iv(x):seed.setdefault(p,(i,))
            else:
                for q,y in leaves(a):
                    if y==x:rules.append((q,p,i))
    M=1+sum(max(0,len(a)+len(b)-1) for a,b,i in rules)
    Q=list(seed)
    for c in Q:
        for a,b,i in rules:
            if a.startswith(c) and a!=c:return 'clash',seed,L+M
            if c.startswith(a):
                d=b+c[len(a):]
                if len(d)>L+M:return 'growth',seed,L+M
                if d not in seed:seed[d]=seed[c]+(i,);Q.append(d)
    return 'finite',seed,L+M

def test_anchor(F,ct):
    status,S=closure(F)
    ct['product '+status]+=1
    if status!='finite':return
    assert all(diag(f) is not None for f in S)
    status,seed,cap=transported_constants(F);assert status=='finite'
    for c,w in seed.items():
        a=ID
        for i in w:a=mul(a,F[i]);assert a is not None
        assert any(p==c and not iv(x) for p,x in leaves(a[1]))
        ct['transported constant witnesses']+=1
    ct['transport saturation comparisons']+=1
    B,ray=cover([f[1] for f in S])
    E={f for f in S if mul(f,f)==f}
    b2,r2=cover([f[1] for f in E]);assert B==b2
    ct['idempotent cover comparisons']+=1
    if B is not None:
        assert max(ht(f[0]) for f in S)<=B
        ds,D,T=domain_closure(F);assert ds=='finite'
        K,M=states_bound(D,T);C=[[('a',0,a),('a',1,b)] for a,b in F]
        R=table(C);d=max(map(diag,S));assert d<=K+M and symbolic(C,R,d)[0]
        ct['finite cover certificates']+=1
        if not any(not vars(f[1]) for f in S):ct['no ground output cover certificates']+=1
    T=S|{ID}
    anchors=[]
    for e in S:
        R={mul(e,s) for s in T}
        # Every domain of eS is an instance of dom(e); domain canonical equality
        # detects a stable domain, a condition weaker than minimal right ideal.
        if any(canon(f[0])!=canon(e[0]) for f in R):continue
        q=conditioned(e);assert all(compatible(s[0],q) for s in S)
        anchors.append(q);ct['stable conditioned anchors']+=1
        if vars(e[1])<=vars(e[0]):
            g=ground(e[1]);assert all(match(s[0],g) is not None for s in S)
            ct['stable deterministic anchors']+=1
            if vars(e[1]):ct['nonground deterministic anchors']+=1
    if anchors:
        b,_=cover(anchors)
        if b is not None:
            assert max(ht(f[0]) for f in S)<=b
            ct['conditioned cover certificates']+=1
            k,U=unary_closure(F,anchors);assert k=='finite'
            assert all(step(a,f) in U for a in U for f in F)
            ct['finite unary certificates']+=1
            if B is None:ct['conditioned-only certificates']+=1

def main():
    rng=random.Random(697);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.6 else rng.choice([V('x'),V('y'),'c','d'])
    for _ in range(500):
        A=[term(2) for _ in range(rng.randrange(1,5))];B,ray=cover(A);L=max(map(ht,A))
        # Independently use first-order unification to check all spine paths
        # through depth L+1, including both boundedness and sharpness.
        good=[]
        for k in range(L+1):
            for w in map(''.join,product('01',repeat=k)):
                s=spine(w);ok=all(compatible(s,a) for a in A)
                predicted=all(not w.startswith(p) for a in A for p,x in leaves(a) if not iv(x))
                assert ok==predicted,(A,w)
                if ok:good.append(k+1)
                ct['spine comparisons']+=1
        if B is None:
            assert max(good)==L+1
            assert all(compatible(spine(ray+'01010'),a) for a in A)
            ct['unbounded compatibility families']+=1
        else:
            assert max(good,default=0)==B
            ct['bounded compatibility families']+=1
        for _ in range(8):
            q=term(3)
            if B is not None and all(compatible(q,a) for a in A):assert ht(q)<=B
            ct['arbitrary pattern comparisons']+=1
    for _ in range(250):test_anchor([flow(term(1),term(1)) for _ in range(rng.randrange(1,4))],ct)
    x,y,u,v,z=map(V,'xyuvz')
    F=[flow(P(x,x),P('c',y)),flow(P(u,v),P(z,'d'))]
    s,S=closure(F);assert s=='finite' and len(S)==4 and all(vars(a) and vars(b) for a,b in S)
    assert cover([f[1] for f in S])[0]==1 and max(map(diag,S))==1
    assert not any(mul(f,g)==mul(g,f) for f,g in [(F[0],F[1])])
    # Deterministic idempotent anchor: identity on arbitrary pairs,
    # plus left and right resets of a coordinate, all accept arbitrary pairs.
    F=[flow(P(x,y),P(x,y)),flow(P(x,y),P(x,'c')),flow(P(x,y),P('d',y))]
    s,S=closure(F);assert s=='finite';e=F[0];assert all(canon(mul(e,f)[0])==canon(e[0]) for f in S)
    assert all(match(f[0],ground(e[1])) is not None for f in S)
    # Every generated flow has private output variables; raw ranges have a
    # common escape ray, but conditioning stable domains closes both rays.
    F=[flow(P(x,u),P(x,P('c',v))),flow(P(y,u),P(P('d',v),y))]
    s,S=closure(F);assert s=='finite' and all(diag(f) is not None for f in S)
    assert all(vars(f[1])-vars(f[0]) for f in S)
    assert cover([f[1] for f in S])[0] is None
    assert all(canon(mul(e,f)[0])==canon(e[0]) for e,f in product(F,S))
    A=[conditioned(e) for e in F];assert cover(A)[0]==1
    k,U=unary_closure(F,A);assert k=='finite'
    assert all(step(a,f) in U for a in U for f in F)
    from check_H_flow_burnside import shared
    assert shared(set(F)) is None
    C=[[('a',0,a),('a',1,b)] for a,b in F];R=table(C);assert symbolic(C,R,2)[0] and not symbolic(C,R,1)[0]
    print('conditional-only control:',len(S),'products,',len(U),'unary states, exact uniform height',max(map(diag,S)))
    F=[flow(P(x,y),P(y,x)),flow(P(x,y),P('c',z)),flow(P(x,y),P('d',z))]
    assert cover([f[1] for f in F])[0] is None
    s,S=closure(F);assert s=='finite' and all(diag(f) is not None for f in S)
    assert all(vars(f[1]) for f in S)
    status,seed,cap=transported_constants(F);assert status=='finite' and set(seed)=={'0','1'}
    assert cover([f[1] for f in S])[0]==1
    from check_H_flow_burnside import shared
    assert shared(set(F)) is None
    print('transported cover control:',len(S),'products, raw generator cover absent, reached constant addresses',sorted(seed))
    F=[flow(x,P(x,'c'))]
    status,_,_=transported_constants(F);assert status=='growth' and diag(F[0]) is None
    F=[flow(x,'c'),flow(P(x,y),x)]
    status,_,_=transported_constants(F);assert status=='clash' and mul(*F) is None
    print(dict(ct));print('explicit nonground collective cover, deterministic-domain, transport growth and clash controls passed')
if __name__=='__main__':main()
