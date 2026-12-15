"""D17: bounded decomposition closure vs bounded address walks.
Standard library only; finite tests, not a proof of uniformity.
"""
from collections import deque, Counter, defaultdict
from itertools import product
import random

def var(t): return isinstance(t, str) and t.startswith('v')
def pair(t): return isinstance(t, tuple) and len(t)==2
def rename(t,i):
    if var(t): return ('v',i,t)
    if pair(t): return tuple(rename(u,i) for u in t)
    return t

def unify(eqs):
    S={}; todo=list(eqs)
    def isv(t): return isinstance(t,tuple) and len(t)==3 and t[0]=='v'
    def walk(t):
        while isv(t) and t in S:t=S[t]
        return t
    def occurs(v,t):
        t=walk(t)
        return t==v or pair(t) and any(occurs(v,u) for u in t)
    while todo:
        a,b=map(walk,todo.pop())
        if a==b:continue
        if isv(b) and not isv(a):a,b=b,a
        if isv(a):
            if occurs(a,b):return False
            S[a]=b
        elif pair(a) and pair(b):todo.extend(zip(a,b))
        else:return False
    return True

def partner(a,b):
    return a[0]==b[0] and a[1]!=b[1] and unify([(rename(a[2],0),rename(b[2],1))])

def graph(C,L):
    # Nodes: syntactic subterms, sharing variables by instance.
    # Identical nonvariable subterms are interned too; this is harmless.
    nodes={};terms=[];children={}
    def intern(t,i):
        key=(i,t)
        if key in nodes:return nodes[key]
        k=len(terms);nodes[key]=k;terms.append(t)
        if pair(t):children[k]=tuple(intern(u,i) for u in t)
        return k
    roots={(i,p):intern(t,i) for i,cl in enumerate(C) for p,(_,_,t) in enumerate(cl)}
    links=[(roots[i,p],roots[j,q]) for i,p,j,q in L]
    return terms,children,links,list(roots.values())

def closure(n,E):
    parent=list(range(n))
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    for i,j in E:parent[root(i)]=root(j)
    return tuple(root(i) for i in range(n))

def equalpairs(e):return {(i,j) for i in range(len(e)) for j in range(len(e)) if e[i]==e[j]}

def next_round(e,children,links):
    edges=list(links)
    for i,ch in children.items():
        for j,dh in children.items():
            if e[i]==e[j]:edges.extend(zip(ch,dh))
    return closure(len(e),edges)

def stack_rel(n,children,links,k):
    words=[''.join(w) for m in range(k+1) for w in product('01',repeat=m)]
    adj=defaultdict(list)
    for a,b in links:
        for w in words:adj[a,w].append((b,w));adj[b,w].append((a,w))
    for a,ch in children.items():
        for d,b in enumerate(ch):
            for w in words:
                if len(w)<k:
                    adj[b,w].append((a,str(d)+w));adj[a,str(d)+w].append((b,w))
    out=set()
    for i in range(n):
        seen={(i,'')};Q=deque(seen)
        while Q:
            v=Q.popleft()
            for z in adj[v]:
                if z not in seen:seen.add(z);Q.append(z)
        out.update((i,j) for j,w in seen if not w)
    return out

def height_of_quotient(terms,children,e,roots):
    lab={};adj={}
    for i,t in enumerate(terms):
        if var(t):continue
        l=('pair',) if pair(t) else ('constant',t)
        if e[i] in lab and lab[e[i]]!=l:return None
        lab[e[i]]=l
        if pair(t):
            ch=tuple(e[j] for j in children[i])
            if e[i] in adj:assert adj[e[i]]==ch
            adj[e[i]]=ch
    memo={};active=set()
    def h(i):
        if i in active:raise ValueError
        if i in memo:return memo[i]
        active.add(i);r=1+max(map(h,adj[i])) if i in adj else 0
        active.remove(i);memo[i]=r;return r
    try:return max((h(e[i]) for i in roots),default=0)
    except ValueError:return None

def check(C,L,ct,limit=3):
    terms,ch,links,roots=graph(C,L);n=len(terms)
    e=closure(n,links);k=0;first=None
    while True:
        if k<=limit:
            assert equalpairs(e)==stack_rel(n,ch,links,k),(C,L,k)
            ct['stack relation checks']+=1
        f=next_round(e,ch,links)
        if equalpairs(e)==equalpairs(f):
            first=k
            break
        e=f;k+=1
        assert k<=n
    # Check additional depths even after stabilization.
    for j in range(k+1,limit+1):
        assert equalpairs(e)==stack_rel(n,ch,links,j)
        ct['stack relation checks']+=1
    h=height_of_quotient(terms,ch,e,roots)
    ordinary=unify([(rename(C[i][p][2],i),rename(C[j][q][2],j)) for i,p,j,q in L])
    assert (h is not None)==ordinary
    if ordinary:
        assert first<=h,(first,h,C,L)
        ct['solvable']+=1;ct['max stable round on soluble']=max(ct['max stable round on soluble'],first)
    else:ct['unsolvable']+=1
    return first,h

def ladder(n,cycle=False):
    # Self-links a,b force X=(Y,U)=(Z,V). Cross-links r force Y_i=(Z_{i+1},W_{i+1}).
    C=[[(0,1,'vX'),(0,0,('vY','vU')),(1,1,'vX'),(1,0,('vZ','vV')),(2,1,'vY'),(2,0,('vZ','vW'))] for _ in range(n)]
    L=[(i,0,i,1) for i in range(n)]+[(i,2,i,3) for i in range(n)]
    L += [(i,4,i+1,5) for i in range(n-1)]
    if cycle:L.append((n-1,4,0,5))
    # Each original equation is one of three directed dependency kinds,
    # X->Y/U, X->Z/V, Y->Z/W. Direct path length <=2 independent of matching.
    assert all(partner(C[i][p],C[j][q]) for i,p,j,q in L)
    return C,L

def closure_control(n):
    # Tree of relay cores with a nonlinear leaf per core. Each leaf equates Y,Z.
    core=[(0,1,('vY','vZ')),(1,1,'vY'),(1,0,('vZ','vW'))]
    leaf=[(0,0,('vT','vT'))]
    C=[core]*n+[leaf]*n
    L=[(i,0,n+i,0) for i in range(n)]+[(i,1,i+1,2) for i in range(n-1)]
    k,h=check(C,L,Counter(),limit=1)
    assert k==1 and h==n,(k,h,n)
    # The repeated incoming r-edge state at every interior core has one
    # forward mark at empty address. Below the root each subtree has only the
    # path end, no path start. Cutting between two such cores preserves marks.
    # Explicit local walk: r link, strict child 0, ascend a+ via child 1,
    # a link at stack 1, descend to repeated T, ascend via child 0,
    # reverse a link at stack 0, descend to Y. All non-strict moves equalities.
    terms,ch,links,roots=graph(C,L)
    # Verify the required Y_i=Z_i equalities in the k=1 graph.
    eq=stack_rel(len(terms),ch,links,1)
    for i in range(n):
        assert (roots[3*i+1],ch[roots[3*i]][1]) in eq
    # In each rank-one closure, keep cores [u,v), their leaves, and close r.
    count=0
    for u in range(1,n):
        for v in range(u+1,n):
            m=v-u
            G=[core]*m+[leaf]*m
            E=[(i,0,m+i,0) for i in range(m)]+[(i,1,i+1,2) for i in range(m-1)]+[(m-1,1,0,2)]
            ports=[(j,q) for i,p,j,q in E]+[(i,p) for i,p,j,q in E]
            assert len(set(ports))==len(ports)
            assert all(partner(G[i][p],G[j][q]) for i,p,j,q in E)
            assert not unify([(rename(G[i][p][2],i),rename(G[j][q][2],j)) for i,p,j,q in E])
            count+=1
    return count

def main():
    rng=random.Random(686);ct=Counter()
    def term(d):
        return (term(d-1),term(d-1)) if d and rng.random()<.55 else rng.choice(['vx','vy','vz','c','d'])
    for _ in range(400):
        C=[[(rng.randrange(2),rng.randrange(2),term(2)) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,7))]
        P=[(i,p) for i,cl in enumerate(C) for p in range(len(cl))];rng.shuffle(P);L=[]
        while P:
            i,p=P.pop();opts=[(j,q) for j,q in P if partner(C[i][p],C[j][q])]
            if opts and rng.random()<.9:
                j,q=rng.choice(opts);P.remove((j,q));L.append((i,p,j,q))
        check(C,L,ct)
    print('400 random concrete matchings:',dict(ct))
    # Explicit chain: equality closure stabilizes in round 1, but depth grows.
    for n in [1,2,4,8,16]:
        C,L=ladder(n);k,h=check(C,L,Counter(),limit=1);print('ladder',n,'stable round',k,'height',h)
        assert h==n,(n,k,h)
        C,L=ladder(n,True);k,h=check(C,L,Counter(),limit=1);assert h is None
    print('5 finite ladders and 5 cyclic ladders passed')
    nclosed=sum(closure_control(n) for n in range(2,9))
    print('7 nonlinear-leaf tree controls;',nclosed,'rank-one closures rejected by ordinary unification')
if __name__=='__main__':main()
