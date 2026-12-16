"""D20: deterministic extraction/copy/constant tables, finite compression.
Finite checks only; does not test the universal pumping theorem."""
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

def partner(a,b):return a[:2]==(b[0],1-b[1]) and solve([(rename(a[2],0),rename(b[2],1))],[]) is not None

# Rows (output prefix, kind, input prefix or constant). No reduction needed.
ID=(('','v',''),)
def transport(src,dst):
    A={}
    for p,x in leaves(src):
        if iv(x):A.setdefault(x,p)
    return tuple((q,'v',A[x]) if iv(x) else (q,'c',x) for q,x in leaves(dst))
def compose(g,h): # h after g, both viewed as extraction functions
    out=[]
    for a,k,b in h:
        if k=='c':out.append((a,k,b));continue
        for c,l,d in g:
            if c.startswith(b):out.append((a+c[len(b):],l,d))
            elif b.startswith(c):
                if l=='c':return None # strict descent below a fixed constant
                out.append((a,l,d+b[len(c):]))
    return tuple(sorted(out))

def build(d,w=''):
    if w in d:return d[w]
    return P(build(d,w+'0'),build(d,w+'1'))
def context(s,z,k):
    for j,b in reversed(list(enumerate(s))):
        f=V('sibling',k,j);z=P(z,f) if b=='0' else P(f,z)
    return z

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
        G={r:ID};Q=deque([r]);seen.add(r);bad=False
        while Q:
            a=Q.popleft()
            for b,h in adj[a]:
                if b not in G:
                    g=None if G[a] is None else compose(G[a],h)
                    if g is None:bad=True
                    G[b]=g;Q.append(b);seen.add(b)
        h0=solve([(T[a],T[b]) for a,b in L if a in G],[T[a] for a in G])
        if bad:
            assert h0 is None,(C,L,G,h0)
            ct['early constant conflict']+=1;h=None
        else:
            cs={i for i,p in G};groups=set(G.values());eq=[]
            for k,g in enumerate(sorted(groups)):
                out={}
                for j,(a,l,b) in enumerate(g):
                    if l=='c':out[a]=b
                    else:
                        x=V('table',k,j);out[a]=x
                        eq.append((V('root'),context(b,x,(k,j))))
                eq.append((V('value',g),build(out)))
            signatures={(tuple(C[i]),tuple(G[i,p] for p in range(len(C[i])))) for i in cs}
            for k,(c,gs) in enumerate(sorted(signatures,key=repr)):
                for (_,_,t),g in zip(c,gs):eq.append((V('value',g),rename(t,('sig',k))))
            for a,b in L:
                if a in G:eq.append((V('value',G[a]),V('value',G[b])))
            h=solve(eq,[V('value',g) for g in groups]);assert h==h0,(C,L,h,h0,groups)
            ct['compressed components']+=1
            ct['max tables']=max(ct['max tables'],len(groups))
            ct['max rows']=max(ct['max rows'],max(map(len,groups)))
        ct['components']+=1;ct['soluble' if h is not None else 'insoluble']+=1
        if h is None:res=None
        elif res is not None:res=max(res,h)
    assert res==solve([(T[a],T[b]) for a,b in L],T.values())
    ct['matchings']+=1

def main():
    rng=random.Random(689);ct=Counter()
    # x -> (x,x) and reverse retain a copy, then extract first copy.
    x=V('x');t=transport(x,P(x,x));u=transport(P(x,x),x)
    assert compose(t,u)==ID
    assert compose(u,t)==(('0','v','0'),('1','v','0'))
    # Nonconserved constant leaves; invalid extraction inside constant.
    assert compose((('','c','c'),),(('','v','0'),)) is None
    assert compose((('0','c','c'),('1','v','')),ID)==(('0','c','c'),('1','v',''))
    def tree(xs):
        if len(xs)==1:return xs[0]
        k=rng.randrange(1,len(xs));return P(tree(xs[:k]),tree(xs[k:]))
    for _ in range(1500):
        C=[]
        for i in range(rng.randrange(1,9)):
            support=rng.sample([V('x'),V('y'),V('z')],rng.randrange(4));c=[]
            for p in range(rng.randrange(1,4)):
                ys=support[:]+rng.choices(support+['c','d'],k=rng.randrange(4))
                if not ys:ys=[rng.choice(['c','d'])]
                rng.shuffle(ys);c.append((rng.randrange(2),rng.randrange(2),tree(ys)))
            C.append(tuple(c))
        A=[(i,p) for i,c in enumerate(C) for p in range(len(c))];rng.shuffle(A);L=[]
        while A:
            a=A.pop();opts=[b for b in A if partner(C[a[0]][a[1]],C[b[0]][b[1]])]
            if opts and rng.random()<.9:b=rng.choice(opts);A.remove(b);L.append((a,b))
        compressed(C,L,ct)
    print('random checks:',dict(ct))
    # Explicit cycle-safe unequal multiplicity example, alternating C/D chain.
    x,y=V('x'),V('y');core=(('a',0,P(x,y)),('b',1,P(P(x,x),P(y,'c'))))
    rev=(('b',0,P(P(x,x),P(y,'c'))),('a',1,P(x,y)))
    C=[core,rev]*10;L=[((i,1),(i+1,0)) for i in range(len(C)-1)]
    for a,b in L:assert partner(C[a[0]][a[1]],C[b[0]][b[1]])
    control=Counter();compressed(C,L,control);L.append(((len(C)-1,1),(0,0)));compressed(C,L,control)
    assert control['soluble']==2
    print('explicit 20-instance path and cycle:',dict(control))
if __name__=='__main__':main()
