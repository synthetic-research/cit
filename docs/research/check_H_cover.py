"""D5: proof-walk extraction, low-cycle cover witnesses, independent unification."""
import random
from collections import Counter, deque

V=lambda t:isinstance(t,str) and t.startswith('v')

def rename(t,i):
    if V(t):return ('v',i,t)
    if isinstance(t,tuple):return ('p',rename(t[0],i),rename(t[1],i))
    return ('c',t)

def unify(eqs):
    S={}
    def walk(t):
        while t[0]=='v' and t in S:t=S[t]
        return t
    def occurs(x,t):
        t=walk(t)
        return x==t or t[0]=='p' and any(occurs(x,a) for a in t[1:])
    eqs=list(eqs)
    while eqs:
        a,b=map(walk,eqs.pop())
        if a==b:continue
        if a[0]!='v' and b[0]=='v':a,b=b,a
        if a[0]=='v':
            if occurs(a,b):return False
            S[a]=b
        elif a[0]==b[0]=='p':eqs.extend(zip(a[1:],b[1:]))
        else:return False
    return True

def equations(C,L):
    return [(rename(C[i][p][2],i),rename(C[j][q][2],j)) for i,p,j,q in L]

def legal(C,L):
    used=set()
    for i,p,j,q in L:
        if (i,p)==(j,q) or (i,p) in used or (j,q) in used:return False
        used.update(((i,p),(j,q)))
        h,s,t=C[i][p];k,z,u=C[j][q]
        if h!=k or s==z or not unify([(rename(t,0),rename(u,1))]):return False
    return True

def certificate(C,L):
    # Node is a local subterm (interned only within its instance).
    nodes=[]; ids={}; child={}; label={}; own={}
    def node(i,t):
        key=i,t
        if key in ids:return ids[key]
        n=len(nodes);nodes.append(key);ids[key]=n;own[n]=i
        if isinstance(t,tuple):label[n]=('pair',);child[n]=tuple(node(i,x) for x in t)
        elif not V(t):label[n]=('constant',t)
        return n
    for i,cl in enumerate(C):
        for _,_,t in cl:node(i,t)
    R={(n,n):() for n in range(len(nodes))}
    def add(a,b,w):
        if (a,b) in R:return False
        R[a,b]=w;R[b,a]=tuple(-x for x in reversed(w));return True
    for k,(i,p,j,q) in enumerate(L,1):add(node(i,C[i][p][2]),node(j,C[j][q][2]),(k,))
    while True:
        change=False
        for (a,b),w in list(R.items()):
            if a in label and b in label and label[a]!=label[b]:return 'clash',own[a],w
            if a in child and b in child:
                for x,y in zip(child[a],child[b]):change|=add(x,y,w)
        for (a,b),w in list(R.items()):
            for c in range(len(nodes)):
                if (b,c) in R:change|=add(a,c,w+R[b,c])
        if not change:break
    # proper-subterm steps alternate with equivalence proof steps
    adj={n:[] for n in child}
    for n,kids in child.items():
        for k in kids:
            for m in child:
                if (k,m) in R:adj[n].append((m,R[k,m]))
    for n in adj:
        todo=deque([(n,())]);seen={n}
        while todo:
            a,w=todo.popleft()
            for b,v in adj[a]:
                if b==n:return 'cycle',own[n],w+v
                if b not in seen:seen.add(b);todo.append((b,w+v))
    return None

def reduce(w):
    s=[]
    for d in w:
        if s and s[-1]==-d:s.pop()
        else:s.append(d)
    return s

def witness(C,L,cert):
    kind,start,w=cert
    def dart(d):
        i,p,j,q=L[abs(d)-1]
        return (i,p,j,q) if d>0 else (j,q,i,p)
    types=[];links=[];adj={}
    def new(i):
        v=len(types);types.append(i);return v
    def edge(v,d,z):
        i,p,j,q=dart(d)
        assert types[v]==i and types[z]==j
        assert (v,d) not in adj and (z,-d) not in adj
        adj[v,d]=z;adj[z,-d]=v;links.append((v,p,z,q))
    def lift(v,path):
        for d in path:
            i,p,j,q=dart(d);assert types[v]==i
            if (v,d) not in adj:edge(v,d,new(j))
            v=adj[v,d]
        return v
    if kind=='cycle':
        r=reduce(w);P=[]
        while len(r)>1 and r[0]==-r[-1]:P.append(r.pop(0));r.pop()
        if r:
            base=new(dart(r[0])[0]);v=base
            for d in r[:-1]:v=lift(v,[d])
            edge(v,r[-1],base)
            root=lift(base,[-d for d in reversed(P)])
        else:root=new(start)
        assert types[root]==start and lift(root,w)==root
    else:
        root=new(start);lift(root,w)
    out=[C[i] for i in types]
    assert legal(out,links)
    assert not unify(equations(out,links)),(C,L,cert,out,links)
    rank=len(links)-len(out)+1
    assert rank==0 if kind=='clash' else rank in (0,1)
    return rank,len(out)

def run_case(C,L,counts):
    assert legal(C,L)
    ok=unify(equations(C,L));cert=certificate(C,L)
    assert ok==(cert is None),(C,L,cert)
    if cert:
        rank,n=witness(C,L,cert);counts[cert[0],rank]+=1
        return n
    counts['solvable',0]+=1;return 0

def main():
    rng=random.Random(675);counts=Counter();mx=0
    def term(depth):
        if depth and rng.random()<0.48:return (term(depth-1),term(depth-1))
        return rng.choice(['vx','vy','c','d'])
    for _ in range(2500):
        C=[[(rng.randrange(2),rng.randrange(2),term(2)) for j in range(rng.randrange(1,5))] for i in range(rng.randrange(1,7))]
        P=[(i,j) for i,cl in enumerate(C) for j in range(len(cl))];rng.shuffle(P);L=[]
        while P:
            i,p=P.pop();h,s,t=C[i][p]
            cand=[(j,q) for j,q in P if C[j][q][:2]==(h,1-s) and unify([(rename(t,0),rename(C[j][q][2],1))])]
            if cand and rng.random()<0.9:
                j,q=rng.choice(cand);P.remove((j,q));L.append((i,p,j,q))
        mx=max(mx,run_case(C,L,counts))
    print('2500 random concrete matchings:',sorted(counts.items()),'max witness vertices',mx)
    counts=Counter()
    # self-loop occurs check, genuinely branching dependency
    run_case([[(0,0,'vx'),(0,1,('vx','vy'))]],[(0,0,0,1)],counts)
    # two parallel links, no individual clash, joint occurs check
    run_case([[(0,1,'vx'),(1,1,'vx')],[(0,0,('vy','vz')),(1,0,'vy')]],[(0,0,1,0),(0,1,1,1)],counts)
    # constructor clash propagated by decomposition
    run_case([[(0,1,'vx'),(1,1,'vx')],[(0,0,('c','vy'))],[(1,0,('d','vz'))]],[(0,0,1,0),(0,1,2,0)],counts)
    print('explicit cases:',sorted(counts.items()))
if __name__=='__main__':main()
