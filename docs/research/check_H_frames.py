"""D31: exact interface frame specialization checks, standard library only."""
from itertools import product
from collections import Counter
import random

def V(*x):return ('v',*x)
def P(a,b):return ('p',a,b)
def iv(t):return isinstance(t,tuple) and t[0]=='v'
def ip(t):return isinstance(t,tuple) and t[0]=='p'
def ht(t):return 1+max(ht(t[1]),ht(t[2])) if ip(t) else 0
def vs(t):return [t] if iv(t) else vs(t[1])+vs(t[2]) if ip(t) else []
def ren(t,k):return V(k,t) if iv(t) else P(ren(t[1],k),ren(t[2],k)) if ip(t) else t
def canon(t):
    m={}
    def f(t):return m.setdefault(t,V(len(m))) if iv(t) else P(f(t[1]),f(t[2])) if ip(t) else t
    return f(t)
def mgu(E):
    S={};E=list(E)
    def f(t):return f(S[t]) if iv(t) and t in S else P(f(t[1]),f(t[2])) if ip(t) else t
    while E:
        a,b=map(f,E.pop())
        if a==b:continue
        if iv(b) and not iv(a):a,b=b,a
        if iv(a):
            if a in vs(b):return None
            S[a]=b
        elif ip(a) and ip(b):E.extend(zip(a[1:],b[1:]))
        else:return None
    return f

def quotient(T,E):
    # Independent congruence-closure and proper-child height calculation.
    ids={};ch={};lab={}
    def node(t):
        if t not in ids:
            i=len(ids);ids[t]=i
            if ip(t):ch[i]=(node(t[1]),node(t[2]));lab[i]=('pair',)
            elif not iv(t):lab[i]=('constant',t)
        return ids[t]
    roots=[node(t) for t in T];links=[(node(a),node(b)) for a,b in E];par=list(range(len(ids)))
    def r(i):
        while par[i]!=i:i=par[i]
        return i
    def join(a,b):
        a,b=r(a),r(b)
        if a==b:return False
        par[a]=b;return True
    for a,b in links:join(a,b)
    while True:
        seen={};change=False
        for i,cs in ch.items():
            j=r(i)
            if j in seen:
                for a,b in zip(cs,seen[j]):change|=join(a,b)
            else:seen[j]=cs
        if not change:break
    L={};C={}
    for i,a in lab.items():
        j=r(i)
        if j in L and L[j]!=a:return None
        L[j]=a
        if i in ch:C[j]=tuple(map(r,ch[i]))
    memo={};active=set()
    def h(i):
        if i in active:raise ValueError
        if i not in memo:
            active.add(i);memo[i]=1+max(map(h,C[i])) if i in C else 0;active.remove(i)
        return memo[i]
    try:return max((h(r(i)) for i in roots),default=0)
    except ValueError:return None

def match(a,b):
    S={}
    def go(a,b):
        if iv(a):return S.setdefault(a,b)==b
        return ip(b) and go(a[1],b[1]) and go(a[2],b[2]) if ip(a) else a==b
    return S if go(a,b) else None
def tup(xs):return 'nil' if not xs else xs[0] if len(xs)==1 else P(xs[0],tup(xs[1:]))
def encode(frame,t):
    s=match(frame,t);assert s is not None
    return tup([s[x] for x in dict.fromkeys(vs(frame))])
def lgg(ts):
    cache={}
    def go(ts):
        if all(ip(t) for t in ts):return P(go(tuple(t[1] for t in ts)),go(tuple(t[2] for t in ts)))
        if all(not iv(t) and not ip(t) and t==ts[0] for t in ts):return ts[0]
        return cache.setdefault(ts,V(len(cache)))
    return go(tuple(ts))
def build(C):
    ports={(i,p):t for i,c in enumerate(C) for p,(_,_,t) in enumerate(c)};R={a:[] for a in ports};F={}
    for a,b in product(ports,repeat=2):
        h,s,t=C[a[0]][a[1]];j,z,u=C[b[0]][b[1]]
        if h==j and s!=z:
            x,y=ren(t,0),ren(u,1);f=mgu([(x,y)])
            if f is not None:R[a].append(b);F[a,b]=canon(f(x))
    return ports,R,F

def specialize(C,F,i,ds):
    c=C[i];E=[(ren(t,'base'),ren(C[b[0]][b[1]][2],('neighbor',p))) for p,(_,_,t) in enumerate(c) if (b:=ds[p]) is not None]
    f=mgu(E)
    if f is None:return None
    old=[f(ren(t,'base')) for _,_,t in c];frames=[V('frame') if b is None else F[(i,p),b] for p,b in enumerate(ds)]
    return old,[encode(a,t) for a,t in zip(frames,old)],frames

def check(C,types,links,ct,rng,extra):
    _,R,F=build(C);ds=[[None]*len(C[i]) for i in types]
    for (i,p),(j,q) in links:ds[i][p]=(types[j],q);ds[j][q]=(types[i],p)
    augmented_types=types[:];aug=links[:]
    if extra:
        for i,k in enumerate(types):
            for p in range(len(C[k])):
                if ds[i][p] is None and R[k,p] and rng.random()<.5:
                    b=rng.choice(R[k,p]);ds[i][p]=b;aug.append(((i,p),(len(augmented_types),b[1])));augmented_types.append(b[0]);ct['attached declarations']+=1
    T={(i,p):ren(t,i) for i,k in enumerate(augmented_types) for p,(_,_,t) in enumerate(C[k])}
    E=[(T[a],T[b]) for a,b in aug];roots=[t for (i,p),t in T.items() if i<len(types)];h=quotient(roots,E)
    spec=[specialize(C,F,k,d) for k,d in zip(types,ds)]
    if None in spec:
        assert h is None;ct['local failure']+=1;return
    old={(i,p):ren(t,i) for i,(a,b,f) in enumerate(spec) for p,t in enumerate(a)}
    new={(i,p):ren(t,i) for i,(a,b,f) in enumerate(spec) for p,t in enumerate(b)}
    D=[(new[a],new[b]) for a,b in links]
    assert quotient(old.values(),D)==h
    h2=quotient(new.values(),D);assert (h is None)==(h2 is None)
    if h is not None:
        K=max(ht(f) for a,b,fs in spec for f in fs)
        J=max(ht(tup([V(i) for i in range(len(set(vs(f))))])) for a,b,fs in spec for f in fs)
        assert h<=h2+K and h2<=h+J
        ct['soluble transformed']+=1
    else:ct['global failure']+=1
    ct['exact specialization comparisons']+=1

def main():
    rng=random.Random(700);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.65 else rng.choice([V('x'),V('y'),'c','d'])
    for _ in range(1000):
        C=[[(rng.randrange(2),rng.randrange(2),term(2)) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,4))]
        _,R,F=build(C);types=[rng.randrange(len(C)) for _ in range(rng.randrange(1,7))];A=[(i,p) for i,k in enumerate(types) for p in range(len(C[k]))];rng.shuffle(A);L=[]
        while A:
            a=A.pop();opts=[b for b in A if (types[b[0]],b[1]) in R[types[a[0]],a[1]]]
            if opts and rng.random()<.8:b=rng.choice(opts);A.remove(b);L.append((a,b))
        check(C,types,L,ct,rng,False);check(C,types,L,ct,rng,True)
    print(dict(ct))
    x,y,z,u,v=map(V,'xyzuv');D=lambda t:P(t,t)
    C=[[('a',0,D(P(x,y))),('a',1,D(P(x,P(z,z))))],[('a',0,u),('a',1,v)]]
    T,R,F=build(C);assert all(len(a)==2 for a in R.values());frame=lgg(list(T.values()));assert iv(frame)
    count=0;variants=[]
    for i,c in enumerate(C):
        for ds in product(*[[None]+R[i,p] for p in range(len(c))]):
            sp=specialize(C,F,i,ds);assert sp is not None
            if ds[0] is not None:assert len(vs(sp[1][0]))==len(set(vs(sp[1][0])))
            variants.append((i,ds,sp));count+=1
    pairs=0
    for (i,ds,a),(j,es,b) in product(variants,repeat=2):
        for p,q in product(range(len(ds)),range(len(es))):
            if ds[p]==(j,q) and es[q]==(i,p):
                assert mgu([(ren(a[1][p],0),ren(b[1][q],1))]) is not None;pairs+=1
    def flow(a,b):
        t=canon(P(a,b));return t[1],t[2]
    def mul(f,g):
        a,b=[ren(t,0) for t in f];c,d=[ren(t,1) for t in g];s=mgu([(b,c)])
        assert s is not None;return flow(s(a),s(d))
    G=[flow(c[0][2],c[1][2]) for c in C];S=set(G);Q=list(S)
    for a in Q:
        for b in G:
            t=mul(a,b)
            if t not in S:S.add(t);Q.append(t)
    assert len(S)==5 and all(mgu([(a,b)]) is not None for a,b in S)
    assert max(ht(mgu([(a,b)])(a)) for a,b in S)==3
    print('nonlinear frame + reset control:',count,'variants,',pairs,'compatible ordered variant links, five products, exact H_3')
    C=[[('a',1,x),('b',1,x)],[('a',0,y),('c',1,y)],[('b',0,'c')],[('c',0,'d')]];_,R,F=build(C)
    a=specialize(C,F,0,[(1,0),(2,0)]);b=specialize(C,F,1,[(0,0),(3,0)]);assert a and b and mgu([(ren(a[1][0],0),ren(b[1][0],1))]) is None
    print('mutual-declaration pair clash control passed')
if __name__=='__main__':main()
