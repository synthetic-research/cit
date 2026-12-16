"""D4: finite tree saturation versus bounded concrete unification."""
from itertools import product
from collections import deque, Counter
import random

V=lambda t:isinstance(t,str) and t.startswith('v')
G=lambda t:not V(t) and (not isinstance(t,tuple) or all(G(x) for x in t))
def vars_(t):
    if V(t):return {t}
    if isinstance(t,tuple):return vars_(t[0])|vars_(t[1])
    return set()
def rename(t,i):
    if V(t):return ('var',i,t)
    if isinstance(t,tuple):return ('pair',rename(t[0],i),rename(t[1],i))
    return ('ground',t)
def unify(eqs):
    sub={}
    def walk(t):
        while t[0]=='var' and t in sub:t=sub[t]
        return t
    def occurs(x,t):
        t=walk(t)
        return t==x or (t[0]=='pair' and (occurs(x,t[1]) or occurs(x,t[2])))
    eqs=list(eqs)
    while eqs:
        a,b=map(walk,eqs.pop())
        if a==b:continue
        if a[0]!='var' and b[0]=='var':a,b=b,a
        if a[0]=='var':
            if occurs(a,b):return False
            sub[a]=b
        elif a[0]==b[0]=='pair':eqs.extend(zip(a[1:],b[1:]))
        else:return False
    return True
def flat(t,u):
    if not unify([(rename(t,0),rename(u,1))]):return None
    def decompose(t,u):
        if G(t) and G(u):return []
        if V(t) and (V(u) or G(u)) or V(u) and G(t):return [(t,u)]
        if V(t) or V(u):raise ValueError('not flat-decomposable')
        return decompose(t[0],u[0])+decompose(t[1],u[1])
    return decompose(t,u)
def prepare(C):
    P=[(i,j,h,s,t) for i,cl in enumerate(C) for j,(h,s,t) in enumerate(cl)]
    edges={}; gs=set()
    for i,j,h,s,t in P:
        for k,l,h2,s2,u in P:
            if h!=h2 or s==s2:continue
            eq=flat(t,u)
            if eq is None:continue
            edges[(i,j),(k,l)]=eq
            for a,b in eq:
                if G(a):gs.add(a)
                if G(b):gs.add(b)
    return P,edges,gs
def summary(nodes,eqs):
    nodes=list(nodes); parent={x:x for x in nodes}
    def root(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]];x=parent[x]
        return x
    for a,b in eqs:
        x,y=root(a),root(b)
        if x!=y:parent[x]=y
    groups={}
    for a in nodes:groups.setdefault(root(a),set()).add(a)
    return list(groups.values())
def bad(blocks):return any(sum(x[0]=='g' for x in b)>1 for b in blocks)
def encode(blocks,keep):
    return frozenset(frozenset(b&keep) for b in blocks if b&keep)
def eq_of(part):
    for b in part:
        a=next(iter(b))
        yield from ((a,x) for x in b if a!=x)
def tag(t,side):return ('g',t) if G(t) else (side,t)
def tree_bad(C):
    _,edges,gs=prepare(C)
    ground={('g',g) for g in gs}
    xs=[set().union(*(vars_(t) for _,_,t in cl)) for cl in C]
    keep=[ground|{('r',x) for x in v} for v in xs]
    states={(i,p):{encode(summary(keep[i],[]),keep[i])} for i,cl in enumerate(C) for p in range(-1,len(cl))}
    while True:
        changed=False
        for (i,p),parts in states.items():
            cur={encode(summary(keep[i],[]),keep[i])}
            for j in range(len(C[i])):
                if j==p:continue
                nxt=set(cur)
                for (a,b),eq in edges.items():
                    if a!=(i,j):continue
                    k,l=b
                    for child in list(states[k,l]):
                        cn={('c',x) for x in xs[k]}
                        trans=lambda x:('c',x[1]) if x[0]=='r' else x
                        ce=[(trans(x),trans(y)) for x,y in eq_of(child)]
                        link=[(tag(x,'r'),tag(y,'c')) for x,y in eq]
                        for current in cur:
                            blocks=summary(keep[i]|cn,list(eq_of(current))+ce+link)
                            if bad(blocks):return True
                            nxt.add(encode(blocks,keep[i]))
                cur=nxt
            if not cur<=parts:parts.update(cur);changed=True
        if not changed:return False
def flatten(t):
    if isinstance(t,tuple):return flatten(t[0])+flatten(t[1])
    return [t]
def linear(C):return all(not isinstance(t,tuple) or all(sum(1 for z in flatten(t) if z==x)==1 for x in vars_(t)) for cl in C for _,_,t in cl)
def graph_bad(C):
    _,edges,_=prepare(C); adj={}; starts=set()
    for (p,q),eq in edges.items():
        for x,y in eq:
            a=(p,x,0);b=(q,y,1);adj.setdefault(a,set()).add(b)
            if G(x):starts.add(a)
    for p,q in product([(i,j) for i,cl in enumerate(C) for j in range(len(cl))],repeat=2):
        if p[0]!=q[0] or p==q:continue
        for x in vars_(C[p[0]][p[1]][2])&vars_(C[q[0]][q[1]][2]):adj.setdefault((p,x,1),set()).add((q,x,0))
    for a in starts:
        seen={a};todo=deque([a])
        while todo:
            z=todo.popleft()
            if z[2]==1 and G(z[1]) and z[1]!=a[1]:return True
            for b in adj.get(z,()):
                if b not in seen:seen.add(b);todo.append(b)
    return False
def brute_bad(C,copies=2):
    P,edges,_=prepare(C)
    L=[(i,j,k,t) for i,j,_,_,t in P for k in range(copies)]
    terms=[rename(t,(i,k)) for i,j,k,t in L]
    adj=[[j for j in range(i+1,len(L)) if (L[i][:2],L[j][:2]) in edges] for i in range(len(L))]
    def rec(mask,eqs):
        if not mask:return False
        i=(mask&-mask).bit_length()-1;rest=mask^(1<<i)
        for j in adj[i]:
            if rest&(1<<j):
                e=eqs+[(terms[i],terms[j])]
                if not unify(e) or rec(rest^(1<<j),e):return True
        return rec(rest,eqs)
    return rec((1<<len(L))-1,[])
def main():
    rng=random.Random(674); leaf=['vx','vy','c','d']; args=list(product(leaf,repeat=2))
    al=list(product(range(2),range(2),args));counts=Counter(); lin=0
    for _ in range(1500):
        C=[[rng.choice(al) for _ in range(rng.randrange(1,3))] for _ in range(2)]
        a,b=tree_bad(C),brute_bad(C)
        counts[a,b]+=1
        if linear(C):
            assert graph_bad(C)==a,(C,a)
            lin+=1
        if b and not a:raise AssertionError((C,a,b))
    print('tree vs bounded matching',counts,'linear cases',lin)
    assert counts=={(False,False):1477,(True,True):23} and lin==1036
    C=[[(0,1,('vx','vy')),(1,1,('vx','c')),(2,1,('vy','c'))],[(0,0,('vz','vz'))],[(1,0,('c','c'))],[(2,0,('d','c'))]]
    assert tree_bad(C) and brute_bad(C,1) and not graph_bad(C)
    print('repeated-variable counterexample confirmed')
if __name__=='__main__':main()
