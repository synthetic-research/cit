"""D22: exact group splitting and boundary-MGU gluing.
Imports the independent direct finite unifier and syntax from D21.
Tests local reductions, not the universal bound or D20's pumping argument.
"""
from check_H_multisource import V,P,iv,ip,leaves,support,rename,solve,partner
from collections import Counter,defaultdict,deque
import random

def mgu(eqs):
    # separate implementation: recursive substitution by eager elimination
    E=list(eqs);S={}
    def apply(t):
        if iv(t) and t in S:return apply(S[t])
        return P(apply(t[1]),apply(t[2])) if ip(t) else t
    while E:
        a,b=map(apply,E.pop())
        if a==b:continue
        if not iv(a) and iv(b):a,b=b,a
        if iv(a):
            if a in support(b):return None
            S[a]=b
        elif ip(a) and ip(b):E.extend([(a[1],b[1]),(a[2],b[2])])
        else:return None
    return apply

def ground(t):return 'nil' if iv(t) else P(ground(t[1]),ground(t[2])) if ip(t) else t
def height(t):return 1+max(height(t[1]),height(t[2])) if ip(t) else 0
def tup(xs):
    if not xs:return 'nil'
    if len(xs)==1:return xs[0]
    return P(xs[0],tup(xs[1:]))

def expand(C,L):
    D=[];F=[];old={};sep=set()
    for i,cl in enumerate(C):
        groups=defaultdict(list)
        for p,(_,_,t) in enumerate(cl):groups[frozenset(support(t))].append(p)
        if len(groups)<=1:
            j=len(D);D.append(cl)
            for p in range(len(cl)):old[i,p]=(j,p)
            continue
        j=len(D);sep.add(j);D.append([])
        for k,(S,ps) in enumerate(groups.items()):
            t=tup(sorted(S,key=repr));head=('synthetic',i,k)
            D[j].append((head,0,t));g=len(D)
            D.append([cl[p] for p in ps]+[(head,1,t)])
            for q,p in enumerate(ps):old[i,p]=(g,q)
            F.append(((j,k),(g,len(ps))))
    F.extend((old[a],old[b]) for a,b in L)
    assert len(F)==len(D)-1
    ports=[p for e in F for p in e];assert len(ports)==len(set(ports))
    assert all(partner(D[a[0]][a[1]],D[b[0]][b[1]]) for a,b in F)
    return D,F,old,sep

def data(C,L):
    T={(i,p):rename(t,i) for i,c in enumerate(C) for p,(_,_,t) in enumerate(c)}
    E=[(T[a],T[b]) for a,b in L]
    return T,E

def gluing(C,L,sep,ct):
    T,E=data(C,L);original=solve(E,T.values())
    adj=defaultdict(list)
    for a,b in L:adj[a[0]].append((b[0],a,b));adj[b[0]].append((a[0],b,a))
    # Pick the root group region (or the singleton separator) and its attached subtrees.
    core={0};Q=[0]
    for i in Q:
        for j,a,b in adj[i]:
            if j not in core and i not in sep and j not in sep:core.add(j);Q.append(j)
    bounds=[];core_eq=[(T[a],T[b]) for a,b in L if a[0] in core and b[0] in core]
    core_roots=[t for a,t in T.items() if a[0] in core];records=[]
    for i in core:
        for j,a,b in adj[i]:
            if j in core:continue
            S={j};Q=[j]
            for k in Q:
                for v,_,_ in adj[k]:
                    if v not in S and v not in core:S.add(v);Q.append(v)
            eq=[(T[u],T[v]) for u,v in L if u[0] in S and v[0] in S]
            roots={u:t for u,t in T.items() if u[0] in S}
            f=mgu(eq);d=solve(eq,roots.values())
            assert (f is None)==(d is None)
            if f is None:
                assert original is None;ct['unsolvable child']+=1;return
            pattern=f(T[b]);assert height(pattern)<=d
            assert max(map(height,map(f,roots.values())))==d
            core_eq.append((T[a],pattern));core_roots.append(pattern)
            records.append((roots,f,pattern,T[a],d));bounds.append(d)
    g=mgu(core_eq);J=solve(core_eq,core_roots)
    assert (g is None)==(original is None)==(J is None)
    if g is None:ct['boundary contradiction']+=1;return
    values={a:ground(g(t)) for a,t in T.items() if a[0] in core}
    for roots,f,pattern,boundary,d in records:
        value=ground(g(boundary));h=mgu([(pattern,value)]);assert h is not None
        assert height(value)<=J
        for a,t in roots.items():
            values[a]=ground(h(f(t)));assert height(values[a])<=d+J
    assert set(values)==set(T)
    assert all(values[a]==values[b] for a,b in L)
    # Check all local terms are simultaneous instances of their original syntax.
    for i,cl in enumerate(C):
        assert solve([(T[i,p],values[i,p]) for p in range(len(cl))],[]) is not None
    assert max(map(height,values.values()),default=0)<=J+max(bounds,default=0)
    ct['successful gluing']+=1;ct['max attached subtrees']=max(ct['max attached subtrees'],len(records))
    ct['max extension bound']=max(ct['max extension bound'],J+max(bounds,default=0))

def main():
    rng=random.Random(691);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.65 else rng.choice([V('x'),V('y'),V('z'),'c','d'])
    for _ in range(1000):
        C=[[(rng.randrange(2),rng.randrange(2),term(2)) for _ in range(rng.randrange(1,4))]];L=[];free=[(0,p) for p in range(len(C[0]))]
        for i in range(1,rng.randrange(2,10)):
            if not free:break
            a=rng.choice(free);A=C[a[0]][a[1]]
            for _ in range(100):
                c=[(rng.randrange(2),rng.randrange(2),term(2)) for _ in range(rng.randrange(1,4))]
                opts=[q for q,b in enumerate(c) if partner(A,b)]
                if opts:break
            else:break
            q=rng.choice(opts);C.append(c);L.append((a,(i,q)));free.remove(a);free.extend((i,p) for p in range(len(c)) if p!=q)
        T,E=data(C,L);h=solve(E,T.values());D,F,old,sep=expand(C,L);U,G=data(D,F)
        assert solve(G,[U[a] for a in old.values()])==h
        ct['split exact']+=1;ct['soluble' if h is not None else 'insoluble']+=1
        ct['max separators']=max(ct['max separators'],len(sep))
        gluing(D,F,sep,ct)
    print('1000 random native trees:',dict(ct))
    # Arbitrarily many sources attached to a balanced core: no repeated support-changing turn.
    x,y=V('x'),V('y');core=[('a',0,P(x,x)),('a',1,P(x,x)),('b',1,P(x,x))];leaf=[('b',0,P(x,x)),('c',1,P(x,y))]
    for n in (1,5,25):
        C=[core]*n+[leaf]*n;L=[((i,1),(i+1,0)) for i in range(n-1)]+[((i,2),(n+i,0)) for i in range(n)]
        D,F,old,sep=expand(C,L);assert len(sep)==n
        A=Counter();gluing(D,F,sep,A);assert A['successful gluing']==1 and A['max attached subtrees']==n
        T,E=data(C,L);assert solve(E,T.values())==1
        print('branching source control',n,dict(A))
if __name__=='__main__':main()
