"""D26: finite suffix-domain specialization and deterministic evaluations.
Finite tests only, not a proof of the periodicity argument."""
from check_H_symbolic_boundary import V,P,iv,ip,ren,canon,mgu,ht,quotient_height,vars
from check_H_flow_burnside import ID,flow,mul,diag
from itertools import product
from collections import Counter
import random

def leaves(t,w=''):
    return leaves(t[1],w+'0')+leaves(t[2],w+'1') if ip(t) else [(w,t)]
def instantiate(t,env):
    return env.get(t,'nil') if iv(t) else P(instantiate(t[1],env),instantiate(t[2],env)) if ip(t) else t
def match(p,t):
    env={}
    def go(a,b):
        if iv(a):return env.setdefault(a,b)==b
        if ip(a):return ip(b) and go(a[1],b[1]) and go(a[2],b[2])
        return a==b
    return env if go(p,t) else None

def refine(f,q):
    a,b=(ren(t,0) for t in f);u=mgu([(b,ren(q,1))])
    return None if u is None else flow(u(a),u(b))

def domain_closure(F,cap=40):
    D={canon(ID[0]):()};Q=list(D);E={}
    for q in Q:
        for i,f in enumerate(F):
            r=refine(f,q)
            if r is None:return 'zero',D,E
            c=canon(r[0]);E[i,q]=(c,r)
            if ht(c)>5:return 'cutoff',D,E
            if c not in D:D[c]=(i,)+D[q];Q.append(c)
            if len(Q)>cap:return 'cutoff',D,E
    return 'finite',D,E

def direct(F,word):
    pairs=[tuple(ren(t,i) for t in F[k]) for i,k in enumerate(word)]
    eq=[(a[1],b[0]) for a,b in zip(pairs,pairs[1:])]
    return pairs,eq

def evaluate(F,E,word):
    # Suffix state is exact domain of remaining original word.
    q=canon(ID[0]);edges=[]
    for i in reversed(word):
        c,r=E[i,q];edges.append((i,q,c,r));q=c
    edges.reverse();t=instantiate(q,{});roots=[t]
    # A leaf trace contains (control,address). A private control identifies a
    # particular decorated edge, occurrence and intermediate syntax focus.
    traces={a:[(('junction',q),a)] for a,_ in leaves(t)};M0=0
    for i,q,c,(a,b) in edges:
        env=match(a,t);assert env is not None
        t2=instantiate(b,env);assert match(q,t2) is not None
        assert match(P(F[i][0],F[i][1]),P(t,t2)) is not None
        first={}
        for u,x in leaves(a):
            if iv(x):first.setdefault(x,u)
        new={}
        for v,x in leaves(b):
            if x not in first or not iv(x):new[v]=[(('junction',q),v)];continue
            u=first[x]
            for addr,_ in leaves(env[x]):
                w=u+addr;trace=list(traces[w]);ops=[('-',bit) for bit in u]+[('+',bit) for bit in reversed(v)]
                for k,(op,bit) in enumerate(ops):
                    if op=='-':assert w.startswith(bit);w=w[1:]
                    else:w=bit+w
                    state=('junction',q) if k==len(ops)-1 else ('private',i,q,v,k)
                    trace.append((state,w))
                if not ops:trace.append((('junction',q),w))
                assert w==v+addr;new[w]=trace
        assert set(new)=={p for p,_ in leaves(t2)}
        t=t2;roots.append(t);traces=new
    return roots,traces

def states_bound(D,E):
    K=max([0,*map(ht,D),*(ht(t) for c,r in E.values() for t in r)])
    M=len(D)
    for c,(a,b) in E.values():
        first={}
        for u,x in leaves(a):
            if iv(x):first.setdefault(x,u)
        for v,x in leaves(b):
            if iv(x) and x in first:M+=max(0,len(first[x])+len(v)-1)
    return K,M

def pump(trace,K,M):
    # Last visits at successive heights prior to final configuration.
    end=len(trace[-1][1]);assert end>K+M
    last={len(w):i for i,(q,w) in enumerate(trace)};seen={}
    for h in range(K,end+1):
        i=last[h];q,w=trace[i]
        if q in seen:
            j=seen[q];u=trace[j][1]
            assert j<i and len(w)>len(u) and w.endswith(u)
            assert min(len(z) for _,z in trace[j:i+1])>=len(u)
            return q,w[:len(w)-len(u)]
        seen[q]=i
    raise AssertionError('no pump')

def closure(F,cap=80):
    S={ID};Q=[ID]
    for f in Q:
        for g in F:
            h=mul(f,g)
            if h is None:return 'zero',S
            if ht(h[0])>5 or ht(h[1])>5:return 'cutoff',S
            if h not in S:S.add(h);Q.append(h)
            if len(S)>cap:return 'cutoff',S
    return 'finite',S

def test(F,ct):
    status,D,E=domain_closure(F);ct['domain '+status]+=1
    if status!='finite':return
    K,M=states_bound(D,E);s,S=closure(F);ct['product '+s]+=1
    if s=='finite':
        assert D.keys()=={canon(f[0]) for f in S}
        assert all(diag(f) is not None for f in S)
    for n in range(1,5):
        for w in product(range(len(F)),repeat=n):
            a,eq=direct(F,w);f=mgu(eq);assert f is not None
            # Verify the finite input projection and the local solution.
            c=canon(f(a[0][0]));assert c in D
            roots,traces=evaluate(F,E,w);assert match(c,roots[0]) is not None
            h=quotient_height([t for pair in a for t in pair],eq);assert h is not None and h<=max(map(ht,roots))
            if s=='finite':assert max(map(ht,roots))<=K+M
            ct['word comparisons']+=1
    ct['max domain states']=max(ct['max domain states'],len(D))

def main():
    rng=random.Random(695);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.6 else rng.choice([V('x'),V('y'),'c','d'])
    for _ in range(250):test([flow(term(1),term(1)) for _ in range(rng.randrange(1,4))],ct)
    print(dict(ct))
    x,y,z=V('x'),V('y'),V('z')
    # Nonperiodic growth even though the domain projection set is finite.
    for F in [[flow(x,P(x,'c'))],[flow(P(x,y),P(P(x,'c'),y))]]:
        status,D,E=domain_closure(F);assert status=='finite';K,M=states_bound(D,E)
        n=K+M+3;roots,tr=evaluate(F,E,(0,)*n)
        a=max(tr,key=len);assert len(a)>K+M;state,extra=pump(tr[a],K,M)
        ps,eq=direct(F,(0,)*n);assert quotient_height([t for p in ps for t in p],eq)>K+M
        assert diag(F[0]) is None
        print('growth control:',len(D),'states',M,'bound',K+M,'observed',len(a),'pump',state,extra)
    # Both generators diagonal; mixed loop grows a shared track. Input patterns
    # remain finite since both generators accept and return pairs.
    F=[flow(P(x,y),P(y,x)),flow(P(x,y),P(P(y,'c'),z))]
    assert all(diag(f) is not None for f in F) and diag(mul(*F)) is None
    status,D,E=domain_closure(F);assert status=='finite';K,M=states_bound(D,E)
    w=(0,1)*(K+M+3);roots,tr=evaluate(F,E,w);a=max(tr,key=len)
    state,extra=pump(tr[a],K,M);ps,eq=direct(F,w)
    assert quotient_height([t for p in ps for t in p],eq)>K+M
    print('mixed diagonal-generator growth control:',len(D),'domain states, bound',K+M,'observed',len(a),'pump',state,extra)
    # Ground reset anchors a recurrent, nonlinear support-changing family.
    F=[flow(P(x,P(x,y)),P(x,P(x,z))),flow(x,P('c',P('c','d'))),flow(x,P('d',P('d','c')))]
    status,D,E=domain_closure(F);assert status=='finite';s,S=closure(F);assert s=='finite' and all(diag(f) is not None for f in S)
    assert max(map(diag,S))==2;assert all(match(q,F[1][1]) is not None for q in D)
    print('ground-reset anchor control:',len(D),'domain patterns',len(S),'products incl identity; exact bound 2')
if __name__=='__main__':main()
