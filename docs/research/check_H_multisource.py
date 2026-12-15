"""D21 finite tests: unrestricted rooted source tables, and source-port covers.
No external packages. This does not test the universal pumping theorem."""
from collections import Counter, defaultdict, deque
import random
from itertools import combinations

def V(*a):return ('v',*a)
def P(a,b):return ('p',a,b)
def iv(t):return isinstance(t,tuple) and t[0]=='v'
def ip(t):return isinstance(t,tuple) and t[0]=='p'
def leaves(t,w=''):
    return leaves(t[1],w+'0')+leaves(t[2],w+'1') if ip(t) else [(w,t)]
def support(t):return {x for _,x in leaves(t) if iv(x)}
def rename(t,i):return V(i,t) if iv(t) else P(rename(t[1],i),rename(t[2],i)) if ip(t) else t

def solve(eqs,roots):
    S={};E=list(eqs)
    def walk(t):
        while iv(t) and t in S:t=S[t]
        return t
    def occ(v,t):
        t=walk(t);return t==v or ip(t) and any(occ(v,z) for z in t[1:])
    while E:
        a,b=map(walk,E.pop())
        if a==b:continue
        if iv(b) and not iv(a):a,b=b,a
        if iv(a):
            if occ(a,b):return None
            S[a]=b
        elif ip(a) and ip(b):E.extend(zip(a[1:],b[1:]))
        else:return None
    def h(t):
        t=walk(t);return 1+max(h(t[1]),h(t[2])) if ip(t) else 0
    return max(map(h,roots),default=0)

def partner(a,b):return a[0]==b[0] and a[1]!=b[1] and solve([(rename(a[2],0),rename(b[2],1))],[]) is not None
# table row = output address, source identifier (None for constant), source address or constant
# extraction from a table at prefix b, placing extracted subtree at output prefix a

def extract(g,b,a):
    out=[]
    for c,s,d in g:
        if c.startswith(b):out.append((a+c[len(b):],s,d))
        elif b.startswith(c):
            if s is None:return None
            out.append((a,s,d+b[len(c):]))
    return out

def emit(src,dst,g,source):
    first={}
    if src is not None:
        for b,x in leaves(src):
            if iv(x):first.setdefault(x,b)
    out=[]
    for a,x in leaves(dst):
        if not iv(x):out.append((a,None,x))
        elif x in first:
            r=extract(g,first[x],a)
            if r is None:return None
            out+=r
        else:out.append((a,source(x),''))
    return tuple(sorted(out,key=repr))

def build(d,w=''):
    return d[w] if w in d else P(build(d,w+'0'),build(d,w+'1'))
def ctx(s,z,k):
    for j,b in reversed(list(enumerate(s))):
        f=V('sib',k,j);z=P(z,f) if b=='0' else P(f,z)
    return z

def compare(C,L,G,original,ct,kind):
    # None signifies a requested strict descendant of a constant.
    if any(g is None for g in G.values()):
        assert original is None;ct[kind+' early']+=1;return
    groups=set(G.values());eq=[]
    for i,g in enumerate(sorted(groups,key=repr)):
        out={}
        for j,(a,s,b) in enumerate(g):
            if s is None:out[a]=b
            else:
                z=V('extract',i,j);out[a]=z;eq.append((V('source',s),ctx(b,z,(i,j))))
        eq.append((V('value',g),build(out)))
    sigs={(tuple(c),tuple(G[i,p] for p in range(len(c)))) for i,c in enumerate(C)}
    for i,(c,gs) in enumerate(sorted(sigs,key=repr)):
        for (_,_,t),g in zip(c,gs):eq.append((V('value',g),rename(t,('sig',i))))
    eq += [(V('value',G[a]),V('value',G[b])) for a,b in L]
    h=solve(eq,[V('value',g) for g in groups]);assert h==original,(C,L,h,original)
    ct[kind+' compressed']+=1
    ct[kind+' max rows']=max(ct[kind+' max rows'],max(map(len,groups),default=0))

def test(C,L,ct):
    N=len(C);ports=[(i,p) for i,c in enumerate(C) for p in range(len(c))];T={a:rename(C[a[0]][a[1]][2],a[0]) for a in ports}
    h=solve([(T[a],T[b]) for a,b in L],T.values());ct['soluble' if h is not None else 'insoluble']+=1
    adj=defaultdict(list)
    for (i,p),(j,q) in L:adj[i].append((j,p,q));adj[j].append((i,q,p))
    G={};parent={};used=set()
    def visit(i,inc,g):
        used.add(i)
        for p,(_,_,t) in enumerate(C[i]):
            if inc is None:G[i,p]=emit(None,t,None,lambda x:(i,x))
            elif p==inc:G[i,p]=g
            else:G[i,p]=None if g is None else emit(C[i][inc][2],t,g,lambda x:(i,x))
        for j,p,q in adj[i]:
            if j not in used:parent[j]=i;visit(j,q,G[i,p])
    visit(0,None,None);assert len(used)==N
    if all(g is not None for g in G.values()):
        bags=[{s for p in range(len(c)) for _,s,_ in G[i,p] if s is not None} for i,c in enumerate(C)]
        for i,bag in enumerate(bags):
            for s in bag:
                origin=s[0];j=i
                while j!=origin:
                    assert s in bags[j];j=parent[j]
                assert s in bags[origin]
        ct['source running intersection']+=1
        ct['rooted max active']=max(ct['rooted max active'],max(map(len,bags)))
    compare(C,L,G,h,ct,'rooted')
    # Directed port graph: matching edges bidirectional, internal turns by support containment.
    A={a:set() for a in ports}
    for a,b in L:A[a].add(b);A[b].add(a)
    for i,c in enumerate(C):
        for p,(_,_,s) in enumerate(c):
            for q,(_,_,t) in enumerate(c):
                if p!=q and support(t)<=support(s):A[i,p].add((i,q))
    reach={}
    for a in ports:
        R={a};Q=[a]
        for b in Q:
            for c in A[b]-R:R.add(c);Q.append(c)
        reach[a]=R
    # Brute SCCs from mutual reachability; source representatives.
    reps={a:min(b for b in reach[a] if a in reach[b]) for a in ports}
    sources=set(reps.values())-{reps[b] for a in A for b in A[a] if reps[a]!=reps[b]}
    assert set().union(*(reach[a] for a in sources))==set(ports)
    for a in sources:assert all(a not in reach[b] for b in sources-{a})
    # shortest multi-source BFS paths; chosen source index + extraction table.
    G={a:(('',a,''),) for a in sources};Q=deque(sorted(sources))
    while Q:
        a=Q.popleft()
        for b in sorted(A[a]):
            if b in G:continue
            if G[a] is None:G[b]=None
            elif a[0]!=b[0]:G[b]=G[a]
            else:G[b]=emit(C[a[0]][a[1]][2],C[b[0]][b[1]][2],G[a],lambda x:(_ for _ in ()).throw(AssertionError('new variable')))
            Q.append(b)
    assert len(G)==len(ports)
    compare(C,L,G,h,ct,'cover')
    ct['max source SCCs']=max(ct['max source SCCs'],len(sources))
    return len(sources)

def main():
    rng=random.Random(690);ct=Counter()
    def tree(d):return P(tree(d-1),tree(d-1)) if d and rng.random()<.65 else rng.choice([V('x'),V('y'),V('z'),'c','d'])
    for _ in range(1000):
        C=[[(rng.randrange(2),rng.randrange(2),tree(2)) for _ in range(rng.randrange(1,4))]];L=[];free=[(0,p) for p in range(len(C[0]))]
        for i in range(1,rng.randrange(2,9)):
            if not free:break
            a=rng.choice(free);A=C[a[0]][a[1]]
            for _ in range(100):
                c=[(rng.randrange(2),rng.randrange(2),tree(2)) for _ in range(rng.randrange(1,4))]
                opts=[q for q,b in enumerate(c) if partner(A,b)]
                if opts:break
            else:break
            q=rng.choice(opts);C.append(c);L.append((a,(i,q)));free.remove(a);free.extend((i,p) for p in range(len(c)) if p!=q)
        test(C,L,ct)
    print('random connected trees:',dict(ct))
    x,y,z=V('x'),V('y'),V('z')
    core=[('a',0,P(x,x)),('a',1,P(x,x))]
    left=[('a',1,P(x,x)),('b',1,P(x,y))];right=[('a',0,P(x,x)),('c',1,P(x,z))]
    C=[left]+[core]*20+[right];L=[((0,0),(1,0))]+[((i,1),(i+1,0)) for i in range(1,21)]
    assert test(C,L,Counter())==2
    # H-positive, unbounded source count: each link joins two incomparable-support blocks.
    core=[('a',0,P(x,P(x,y))),('a',1,P(x,P(x,z)))]
    for n in [2,5,20]:
        C=[core]*n;L=[((i,1),(i+1,0)) for i in range(n-1)]
        assert test(C,L,Counter())==n+1
    print('two-source 22-node path and unbounded-source controls passed')
if __name__=='__main__':main()
