"""D19: prefix tables and exact compression on finite balanced matchings."""
from collections import Counter, defaultdict, deque
import random

def V(*a): return ('v',*a)
def P(a,b): return ('p',a,b)
def iv(t): return isinstance(t,tuple) and t[0]=='v'
def ip(t): return isinstance(t,tuple) and t[0]=='p'
def leaves(t,w=''):
    if ip(t): return leaves(t[1],w+'0')+leaves(t[2],w+'1')
    return [(w,t)]
def rename(t,i):
    if iv(t): return V(i,t)
    if ip(t): return P(rename(t[1],i),rename(t[2],i))
    return t

def solve(eqs, roots):
    S={}; E=list(eqs)
    def walk(t):
        while iv(t) and t in S:t=S[t]
        return t
    def occurs(v,t):
        t=walk(t);return t==v or ip(t) and any(occurs(v,z) for z in t[1:])
    while E:
        a,b=map(walk,E.pop())
        if a==b:continue
        if iv(b) and not iv(a):a,b=b,a
        if iv(a):
            if occurs(a,b):return None
            S[a]=b
        elif ip(a) and ip(b):E.extend(zip(a[1:],b[1:]))
        else:return None
    def h(t):
        t=walk(t);return 1+max(h(t[1]),h(t[2])) if ip(t) else 0
    return max(map(h,roots),default=0)

def partner(a,b):return a[:2]==(b[0],1-b[1]) and solve([(rename(a[2],0),rename(b[2],1))],[]) is not None

def reduce_table(T):
    D=dict(T)
    while True:
        change=False
        for a,b in list(D.items()):
            if a.endswith('0') and b.endswith('0') and D.get(a[:-1]+'1')==b[:-1]+'1':
                del D[a];del D[a[:-1]+'1'];D[a[:-1]]=b[:-1];change=True;break
        if not change:return tuple(sorted(D.items()))
ID=(('',''),)

def compose(g,h): # h after g
    out=[]
    for p,q in g:
        for r,s in h:
            if r.startswith(q):out.append((p+r[len(q):],s))
            elif q.startswith(r):out.append((p,s+q[len(r):]))
    return reduce_table(out)

def transport(t,u):
    A=defaultdict(list);B=defaultdict(list)
    for w,x in leaves(t):A[x].append(w)
    for w,x in leaves(u):B[x].append(w)
    assert {x:len(w) for x,w in A.items()}=={x:len(w) for x,w in B.items()}
    return reduce_table([(p,q) for x,ps in A.items() for p,q in zip(ps,B[x])])

def build(d,w=''):
    if w in d:return d[w]
    return P(build(d,w+'0'),build(d,w+'1'))

def compressed(C,L,ct):
    ports=[(i,p) for i,c in enumerate(C) for p in range(len(c))]
    T={(i,p):rename(C[i][p][2],i) for i,p in ports}
    adj=defaultdict(list)
    for i,c in enumerate(C):
        for p in range(len(c)):
            for q in range(len(c)):
                if p!=q:adj[i,p].append(((i,q),transport(c[p][2],c[q][2])))
    for a,b in L:adj[a].append((b,ID));adj[b].append((a,ID))
    seen=set();res=0
    for r in ports:
        if r in seen:continue
        G={r:ID};Q=deque([r]);seen.add(r)
        while Q:
            a=Q.popleft()
            for b,h in adj[a]:
                if b not in G:G[b]=compose(G[a],h);Q.append(b);seen.add(b)
        cs={i for i,p in G};groups=set(G.values());eq=[]
        for k,g in enumerate(sorted(groups)):
            x=[V('table',k,j) for j in range(len(g))]
            eq += [(V('root'),build({a:y for (a,b),y in zip(g,x)})),(V('value',g),build({b:y for (a,b),y in zip(g,x)}))]
        signatures={(tuple(C[i]),tuple(G[i,p] for p in range(len(C[i])))) for i in cs}
        for k,(c,gs) in enumerate(sorted(signatures,key=repr)):
            for (_,_,t),g in zip(c,gs):eq.append((V('value',g),rename(t,('sig',k))))
        for a,b in L:
            if a in G:eq.append((V('value',G[a]),V('value',G[b])))
        h=solve(eq,[V('value',g) for g in groups]);h0=solve([(T[a],T[b]) for a,b in L if a in G],[T[a] for a in G])
        assert h==h0,(C,L,h,h0,groups)
        ct['component comparisons']+=1;ct['soluble' if h is not None else 'insoluble']+=1
        ct['max transports']=max(ct['max transports'],len(groups))
        if h is None:res=None
        elif res is not None:res=max(res,h)
    assert res==solve([(T[a],T[b]) for a,b in L],T.values())
    ct['matching comparisons']+=1

def main():
    rng=random.Random(688);ct=Counter()
    # Order-two swap of cylinders of different prefix lengths.
    t=P(V('x'),P(V('y'),V('z')));u=P(V('y'),P(V('x'),V('z')))
    g=transport(t,u);assert compose(g,g)==ID
    r=transport(t,P(P(V('x'),V('y')),V('z')));seen={ID};s=ID
    for _ in range(15):s=compose(s,r);assert s not in seen;seen.add(s)
    assert len(seen)==16
    def tree(xs):
        if len(xs)==1:return xs[0]
        k=rng.randrange(1,len(xs));return P(tree(xs[:k]),tree(xs[k:]))
    for _ in range(1200):
        C=[]
        for i in range(rng.randrange(1,9)):
            xs=rng.choices([V('x'),V('y'),V('z'),'c','d'],k=rng.randrange(1,6));c=[]
            for p in range(rng.randrange(1,4)):
                ys=xs[:];rng.shuffle(ys);c.append((rng.randrange(2),rng.randrange(2),tree(ys)))
            C.append(tuple(c))
        A=[(i,p) for i,c in enumerate(C) for p in range(len(c))];rng.shuffle(A);L=[]
        while A:
            a=A.pop();opts=[b for b in A if partner(C[a[0]][a[1]],C[b[0]][b[1]])]
            if opts and rng.random()<.9:b=rng.choice(opts);A.remove(b);L.append((a,b))
        compressed(C,L,ct)
    print('1200 random concrete matchings; exact compressed minimum heights:',dict(ct))
    print('order-two and infinite-order prefix-table controls passed')
if __name__=='__main__':main()
