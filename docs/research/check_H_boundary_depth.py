"""D39 finite checks: bounded address MGUs and DFS pattern elimination.
Requires D31 check_H_frames.py. No MSO compiler or universal H solver.
"""
from check_H_frames import V,P,iv,ip,ht,vs,ren,mgu,quotient,build,match
from itertools import product
from collections import Counter,defaultdict
import random


def canon_list(ts):
    M={}
    def f(t):return M.setdefault(t,V(len(M))) if iv(t) else P(f(t[1]),f(t[2])) if ip(t) else t
    return tuple(f(t) for t in ts)

def ground(t,S):
    if iv(t):return S.get(t,'nil')
    if ip(t):return P(ground(t[1],S),ground(t[2],S))
    return t

def match_list(ts,us):
    M={}
    for t,u in zip(ts,us):
        r=match(t,u)
        if r is None:return None
        for x,v in r.items():
            if M.setdefault(x,v)!=v:return None
    return M

def frontier(T,E,d):
    W=[w for n in range(d+1) for w in product((0,1),repeat=n)]
    parent={(p,w):(p,w) for p in T for w in W};labels={};occ=defaultdict(list)
    def root(x):
        while parent[x]!=x:parent[x]=parent[parent[x]];x=parent[x]
        return x
    def union(a,b):parent[root(a)]=root(b)
    def walk(t,p,w=()):
        if iv(t):occ[t].append((p,w));return
        labels[p,w]=('pair',) if ip(t) else ('const',t)
        if ip(t):
            walk(t[1],p,w+(0,));walk(t[2],p,w+(1,))
    for p,t in T.items():walk(t,p)
    for p,q in E:
        for w in W:union((p,w),(q,w))
    for O in occ.values():
        for w in W:
            L=[(p,u+w) for p,u in O if len(u+w)<=d]
            for a in L[1:]:union(L[0],a)
    lab={}
    for a,l in labels.items():
        r=root(a);assert lab.setdefault(r,l)==l
    def pat(p,w=()):
        r=root((p,w));l=lab.get(r)
        if l is None:return V('frontier',r)
        if l[0]=='const':return l[1]
        assert len(w)<d
        return P(pat(p,w+(0,)),pat(p,w+(1,)))
    return {p:pat(p) for p in T}

def dfs_eliminate(variables,relations,ct):
    # Relations (scope, tuple of patterns) with independently fresh variables.
    G={v:set() for v in variables}
    for scope,pat in relations:
        for v in scope:G[v].update(set(scope)-{v})
    parent={};anc={};child=defaultdict(list);order=[]
    def visit(v,a):
        anc[v]=a;parent[v]=a[-1] if a else None;order.append(v)
        if a:child[a[-1]].append(v)
        for u in sorted(G[v],key=repr):
            if u not in anc:visit(u,a+(v,))
    for v in variables:
        if v not in anc:visit(v,())
    dep=max((len(a)+1 for a in anc.values()),default=0)
    ct['max DFS depth']=max(ct['max DFS depth'],dep)
    local=defaultdict(set);summary={};full={};B=0
    for scope,p in relations:
        if not scope:continue
        v=max(scope,key=lambda x:len(anc[x]));chain=anc[v]+(v,)
        assert set(scope)<=set(chain)
        # Canonicalize scope order as well as pattern variable names.
        I=sorted(range(len(scope)),key=lambda i:chain.index(scope[i]));key=(tuple(scope[i] for i in I),canon_list(tuple(p[i] for i in I)))
        local[v].add(key)
    for v in reversed(order):
        chain=anc[v]+(v,)
        R=local[v]|{(chain,summary[u]) for u in child[v]}
        E=[]
        for i,(scope,p) in enumerate(sorted(R,key=repr)):
            E.extend((x,ren(t,('relation',v,i))) for x,t in zip(scope,p))
        f=mgu(E)
        if f is None:return None
        full[v]=canon_list(tuple(f(x) for x in chain));summary[v]=canon_list(full[v][:-1]);B=max(B,max(map(ht,full[v]),default=0))
        ct['forest nodes eliminated']+=1
        ct['duplicate child summaries removed']+=len(child[v])-len({summary[u] for u in child[v]})
    S={}
    for v in order:
        env=match_list(full[v][:-1],tuple(S[x] for x in anc[v]));assert env is not None
        S[v]=ground(full[v][-1],env)
    assert max(map(ht,S.values()),default=0)<=dep*B
    assert all(match_list(p,tuple(S[x] for x in scope)) is not None for scope,p in relations)
    return S

def check_system(variables,relations,ct):
    E=[(x,ren(t,('full',i))) for i,(scope,p) in enumerate(relations) for x,t in zip(scope,p)]
    h=quotient(list(variables)+[t for e in E for t in e],E)
    s=dfs_eliminate(variables,relations,ct)
    assert (s is None)==(h is None)
    ct['forest comparisons']+=1;ct['forest failures']+=s is None
    return s

def random_systems(rng,ct):
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.55 else rng.choice([V(0),V(1),V(2),'c','d'])
    for _ in range(450):
        X=[V('core',i) for i in range(rng.randint(1,12))];R=[];chains={}
        for i,x in enumerate(X):
            a=rng.choice([()]+[s for s in chains.values() if len(s)<4]);chains[x]=a+(x,)
            for j in range(rng.randint(0,4)):
                scope=tuple(rng.sample(chains[x],rng.randint(1,len(chains[x]))));pat=tuple(term(2) for x in scope);R.append((scope,pat))
        check_system(X,R,ct)

def concrete(rng,ct):
    for _ in range(500):
        # Core terms pair roots of variables, all-nil gives H_1.
        C=[[(rng.randrange(2),rng.randrange(2),P(V(rng.randrange(4)),V(rng.randrange(4)))) for _ in range(rng.randint(1,4))] for i in range(rng.randint(1,3))]
        n=rng.randint(1,12);types=[rng.randrange(len(C)) for _ in range(n)];_,R,_=build(C)
        T={(i,p):ren(t,i) for i,k in enumerate(types) for p,(_,_,t) in enumerate(C[k])};A=list(T);rng.shuffle(A);links=[]
        while A:
            a=A.pop();opts=[b for b in A if (types[b[0]],b[1]) in R[types[a[0]],a[1]]]
            if opts and rng.random()<.65:b=rng.choice(opts);A.remove(b);links.append((a,b))
        f=mgu([(T[a],T[b]) for a,b in links]);assert f is not None
        B=frontier(T,links,1);assert canon_list(B.values())==canon_list(f(t) for t in T.values());ct['frontier MGU comparisons']+=1
        occupied={p for e in links for p in e};free=[p for p in T if p not in occupied];relations=[];E=[(T[a],T[b]) for a,b in links];terms=list(T.values());local=[];bad=False
        def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.7 else rng.choice([V(0),V(1),'nil','c','d'])
        for j,p in enumerate(free):
            if rng.random()<.25:continue
            t=ren(term(2),('terminal',j))
            # Use only originally legal terminal attachments.
            if mgu([(T[p],t)]) is None:continue
            E.append((T[p],t));terms.append(t)
            g=mgu([(B[p],t)])
            if g is None:bad=True;continue
            X=tuple(dict.fromkeys(vs(B[p])));relations.append((X,canon_list(g(x) for x in X)));local.append((X,tuple(g(x) for x in X),g(t),p,t))
        h=quotient(terms,E);ct['concrete comparisons']+=1
        if bad:assert h is None;ct['local contact failures']+=1;continue
        X=tuple(dict.fromkeys(v for b in B.values() for v in vs(b)))
        S=check_system(X,relations,ct);assert (S is None)==(h is None)
        if S is None:ct['global contact failures']+=1;continue
        out={p:ground(t,S) for p,t in B.items()};assert all(out[a]==out[b] for a,b in links)
        for i in range(n):
            ps=[p for p in T if p[0]==i];assert match_list(tuple(T[p] for p in ps),tuple(out[p] for p in ps)) is not None
        for X,pat,u,p,t in local:
            env=match_list(pat,tuple(S[x] for x in X));assert env is not None
            g=ground(u,env);assert g==out[p] and match(t,g) is not None
        ct['reconstructed concrete solutions']+=1


def deeper_frontiers(rng,ct):
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.6 else rng.choice([V(0),V(1),V(2),'nil','c','d'])
    for _ in range(500):
        T={(i,p):ren(term(3),i) for i in range(rng.randint(1,5)) for p in range(rng.randint(1,3))};A=list(T);rng.shuffle(A);links=[]
        while A:
            a=A.pop()
            if A and rng.random()<.7:
                b=A.pop();links.append((a,b))
        E=[(T[a],T[b]) for a,b in links];d=quotient(T.values(),E)
        if d is None or d>5:continue
        f=mgu(E);assert f is not None
        B=frontier(T,links,d);assert canon_list(B.values())==canon_list(f(t) for t in T.values())
        ct['deeper frontier comparisons']+=1;ct['max frontier height']=max(ct['max frontier height'],d)


def controls(ct):
    # Connected star of unbounded size but simple paths have <=3 vertices.
    for n in (1,10,100,500):
        x=V('center');Y=[V('leaf',i) for i in range(n)];R=[((x,y),(P(V(0),V(0)),V(1))) for y in Y]
        S=check_system([x]+Y,R,ct);assert S is not None and ht(S[x])==1
        ct['star controls']+=1
    # Unbounded path can force unbounded height; equality-only variant stays flat.
    for n in (1,5,15,30):
        X=[V('path',i) for i in range(n+1)];R=[((a,b),(P(V(0),'nil'),V(0))) for a,b in zip(X,X[1:])]
        S=check_system(X,R,ct);assert S is not None and ht(S[X[0]])==n
        R=[((a,b),(V(0),V(0))) for a,b in zip(X,X[1:])];S=check_system(X,R,ct);assert all(ht(t)==0 for t in S.values());ct['path controls']+=2

def main():
    rng=random.Random(720);ct=Counter();random_systems(rng,ct);concrete(rng,ct);deeper_frontiers(rng,ct);controls(ct);print(dict(ct))
if __name__=='__main__':main()
