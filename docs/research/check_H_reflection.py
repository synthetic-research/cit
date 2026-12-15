"""D41 finite controls: prefix-map compression and labeled DFS retractions.
Uses D31's native partner table and independent quotient. No MSO compiler.
"""
from check_H_frames import V,P,iv,ip,ren,build,quotient
from collections import Counter,defaultdict,deque
from itertools import product
import random

I=('','')
def compose(f,g):
    a,b=f;c,d=g
    if b.startswith(c):return a,d+b[len(c):]
    if c.startswith(b):return a+c[len(b):],d
    return None

def apply(f,w):
    a,b=f
    return b+w[len(a):] if w.startswith(a) else None

def edges(T,links,owner):
    occ=defaultdict(list);rigid=[]
    def visit(t,p,w=''):
        if iv(t):occ[owner(p),t].append((p,w));return
        rigid.append(((p,0),w,'pair' if ip(t) else t))
        if ip(t):visit(t[1],p,w+'0');visit(t[2],p,w+'1')
    for p,t in T.items():visit(t,p)
    linear=set();turn=set()
    for a,b in links:
        linear.update([((a,0),(b,1),I),((b,0),(a,1),I)])
    for O in occ.values():
        for (a,u),(b,v) in product(O,repeat=2):
            if a!=b:linear.add(((a,1),(b,0),(u,v)))
            elif u!=v:turn.add(((a,1),(a,0),(u,v)))
    return linear,turn,rigid

def saturation(nodes,edges,cap):
    out=defaultdict(set)
    for a,b,f in edges:out[a].add((b,f))
    S=set()
    for a in nodes:
        seen={(a,I)};Q=[(a,I)]
        for b,f in Q:
            for c,g in out[b]:
                h=compose(f,g)
                if h is None:continue
                if max(map(len,h))>cap:return None
                if (c,h) not in seen:seen.add((c,h));Q.append((c,h))
        S.update((a,b,f) for b,f in seen)
    return S

def reach(seeds,E,cap):
    out=defaultdict(set)
    for a,b,f in E:out[a].add((b,f))
    S=set(seeds);Q=list(S)
    for a,w,l in Q:
        for b,f in out[a]:
            v=apply(f,w)
            if v is None:continue
            assert len(v)<=cap
            if (b,v,l) not in S:S.add((b,v,l));Q.append((b,v,l))
    return S

def retract(nodes,E):
    # DFS forest; exact labeled graph (loops retained). Each duplicate child
    # type maps to the retained child, including all its ancestor edges.
    adj=defaultdict(set);lab=defaultdict(set)
    for a,b,f in E:lab[a,b].add(f);adj[a].add(b);adj[b].add(a)
    seen=set();rep={};depth=0
    def dfs(v,A):
        nonlocal depth
        seen.add(v);depth=max(depth,len(A)+1);children=[]
        for u in sorted(adj[v],key=repr):
            if u not in seen:children.append(dfs(u,A+(v,)))
        sig=(frozenset(lab[v,v]),tuple((frozenset(lab[v,a]),frozenset(lab[a,v])) for a in A))
        groups={};kept=[v]
        for key,U in children:
            if key not in groups:groups[key]=U
            else:
                assert len(U)==len(groups[key]);rep.update(zip(U,groups[key]))
        # frozenset repr order need not be canonical across equal objects;
        # use a canonical serialization for ordering below instead.
        keys=sorted(groups,key=canon_key)
        for key in keys:kept+=groups[key]
        return (sig,tuple(keys)),kept
    def canon_key(x):
        if isinstance(x,frozenset):return ('s',tuple(sorted(map(canon_key,x))))
        if isinstance(x,tuple):return ('t',tuple(map(canon_key,x)))
        return ('a',repr(x))
    K=[]
    for v in sorted(nodes,key=repr):
        if v not in seen:K+=dfs(v,())[1]
    def root(v):
        while v in rep:v=rep[v]
        return v
    D={v:root(v) for v in nodes};K=set(K)
    assert set(D.values())==K and all(D[v]==v for v in K)
    assert all((D[a],D[b],f) in E for a,b,f in E)
    return K,D,depth

def concrete(rng,ct):
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.63 else rng.choice([V(0),V(1),'nil','c'])
    for _ in range(700):
        C=[[(rng.randrange(2),rng.randrange(2),term(2)) for _ in range(rng.randint(1,3))] for _ in range(rng.randint(1,3))]
        _,R,_=build(C);types=[rng.randrange(len(C)) for _ in range(rng.randint(1,8))]
        T={(i,p):ren(t,i) for i,k in enumerate(types) for p,(_,_,t) in enumerate(C[k])};A=list(T);rng.shuffle(A);links=[]
        while A:
            a=A.pop();opts=[b for b in A if (types[b[0]],b[1]) in R[types[a[0]],a[1]]]
            if opts and rng.random()<.8:b=rng.choice(opts);A.remove(b);links.append((a,b))
        h=quotient(T.values(),[(T[a],T[b]) for a,b in links]);ct['native matchings']+=1
        if h is None:ct['insoluble skipped']+=1;continue
        nodes=list(product(T,(0,1)));E,F,seeds=edges(T,links,lambda p:p[0]);S=saturation(nodes,E,h);assert S is not None
        full=reach(seeds,E|F,h);W={a for a,b,f in F}|{b for a,b,f in F};M={(a,b,f) for a,b,f in S if a in W and b in W}|F
        start=reach(seeds,S,h);mid=reach([x for x in start if x[0] in W],M,h)
        end=reach(start|mid,S,h);assert end==full
        K,D,dep=retract(W,M);ct['reflection vertices']+=len(W);ct['retained vertices']+=len(K)
        ct['macro edges']+=len(M);ct['exact propagation comparisons']+=1;ct['reached configurations']+=len(full)
        if W:
            B={(a,b,f) for a,b,f in M if a in K and b in K};mapped=reach([(D[a],w,l) for a,w,l in start if a in W],B,2*h)
            assert all((D[a],w,l) in mapped for a,w,l in mid)

def stars(ct):
    for n in (1,10,100,500):
        E=set();nodes=list(range(n+1))
        for i in range(1,n+1):E.update([(0,i,('0','1')),(i,0,('1','0')),(i,i,I)])
        K,D,d=retract(nodes,E);assert len(K)==2 and d==2
        S=reach([(0,'0','label')],E,1)
        B={(a,b,f) for a,b,f in E if a in K and b in K}
        assert {(D[a],w,l) for a,w,l in S}==reach([(0,'0','label')],B,1)
        ct['unbounded-star controls']+=1

def window_controls(ct):
    # Template names: S source, C nonlinear cap, W wire, D two negative ports.
    # A trace item is (kind, source port, target port, prefix map).
    def leg(a,b,n,forward):
        out=[];cur=a
        enter,leave=(0,1) if forward else (1,0)
        for _ in range(n):
            out.append(('link',cur,('W',enter),I))
            out.append(('share',('W',enter),('W',leave),I));cur=('W',leave)
        out.append(('link',cur,b,I));return out
    def folds(trace):
        types=[trace[0][1][0]];links=[];v=0
        for kind,a,b,f in trace:
            assert types[v]==a[0]
            if kind=='link':
                types.append(b[0]);u=len(types)-1;links.append((v,a[1],u,b[1]));v=u
            else:assert a[0]==b[0]
        par=list(range(len(types)))
        def root(i):
            while par[i]!=i:i=par[i]
            return i
        while True:
            tab={};changed=False
            for a,p,b,q in links:
                for x,i,y,j in [(a,p,b,q),(b,q,a,p)]:
                    u,v=root(x),root(y);key=(u,i)
                    if key not in tab:tab[key]=(v,j);continue
                    z,k=tab[key];z=root(z)
                    if j!=k or types[v]!=types[z]:return False
                    if v!=z:par[v]=z;changed=True
            if not changed:return True
    for k in (1,2,5,10,20):
        n=k+1
        # First leg starts at a genuine rigid pair address 1 of S.
        T=leg(('S',0),('D',0),n,True)
        for i in range(5):
            T.append(('share',('D',0),('D',1),('','0')))
            T+=leg(('D',1),('C',0),n,False)
            T.append(('share',('C',0),('C',0),('0','1')))
            if i<4:T+=leg(('C',0),('D',0),n,True)
        w='1'
        for kind,a,b,f in T:w=apply(f,w);assert w is not None
        assert w=='1'*6 and not folds(T)
        # Testing maximal windows suffices for all shorter windows.
        for j in range(len(T)-k+1):assert folds(T[j:j+k]);ct['foldable local windows']+=1
        ct['local-window controls']+=1

def main():
    rng=random.Random(722);ct=Counter();concrete(rng,ct);stars(ct);window_controls(ct);print(dict(ct))
if __name__=='__main__':main()
