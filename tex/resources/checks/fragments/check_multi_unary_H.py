"""D3: bounded matching enumeration versus finite counter criterion."""
from collections import deque, Counter
from itertools import product
import random

V={'x','y'}

def partner(p,q):
    _,_,h,s,u,x=p; _,_,j,t,v,y=q
    if h!=j or s==t: return False
    if x not in V and y not in V: return u==v and x==y
    if x not in V: return u.startswith(v)
    if y not in V: return v.startswith(u)
    return u.startswith(v) or v.startswith(u)

def graph_bad(C):
    P=[(i,j,*l) for i,cl in enumerate(C) for j,l in enumerate(cl)]
    n=2*len(P); adj=[[] for _ in range(n)]
    def add(i,j,w): adj[i].append((j,w))
    for i,p in enumerate(P):
        for j,q in enumerate(P):
            if partner(p,q):
                u,v=p[-2],q[-2]
                ops=[(1,c) for c in reversed(u[len(v):])] if u.startswith(v) else [(-1,c) for c in v[len(u):]]
                a=2*i
                for k,op in enumerate(ops):
                    b=2*j+1 if k==len(ops)-1 else len(adj)
                    if b==len(adj): adj.append([])
                    add(a,b,op); a=b
                if not ops: add(a,2*j+1,(0,''))
            if i!=j and p[0]==q[0] and p[-1]==q[-1] and p[-1] in V: add(2*i+1,2*j,(0,''))
    M=len(adj)
    edges=[(a,b,k,c) for a,es in enumerate(adj) for b,(k,c) in es]
    def dist(src,sign):
        d=[float('inf')]*M
        if src is None: d=[0]*M
        else:d[src]=0
        for i in range(M):
            ch=False
            for a,b,k,c in edges:
                if d[a]+sign*k<d[b]:d[b]=d[a]+sign*k;ch=True
            if not ch:return d
        return None
    if dist(None,1) is None or dist(None,-1) is None:return True
    for i,p in enumerate(P):
        if p[-1] in V:continue
        lo,neg_hi=dist(2*i,1),dist(2*i,-1)
        for j,q in enumerate(P):
            a,b=lo[2*j+1],neg_hi[2*j+1]
            if a==float('inf'):continue
            if q[-1] not in V:
                if p[-1]!=q[-1] or a!=0 or b!=0:return True
            elif a<0:return True
    pushes=[(b,c) for a,b,k,c in edges if k==1]
    pops={}
    for a,b,k,c in edges:
        if k==-1:pops.setdefault(a,set()).add(c)
    for start,c in set(pushes):
        seen={(start,0)}; q=deque(seen)
        while q:
            a,h=q.popleft()
            if h==0 and any(d!=c for d in pops.get(a,())):return True
            for b,(k,_) in adj[a]:
                hh=h+k
                if 0<=hh<M and (b,hh) not in seen:seen.add((b,hh));q.append((b,hh))
    return False

def unify(eqs):
    sub={}
    def walk(t):
        while t[0]=='v' and t in sub:t=sub[t]
        return t
    def occurs(v,t):
        t=walk(t)
        return t==v or (t[0]=='f' and occurs(v,t[2]))
    eqs=list(eqs)
    while eqs:
        a,b=map(walk,eqs.pop())
        if a==b:continue
        if a[0]!='v' and b[0]=='v':a,b=b,a
        if a[0]=='v':
            if occurs(a,b):return False
            sub[a]=b
        elif a[0]==b[0]=='f' and a[1]==b[1]:eqs.append((a[2],b[2]))
        else:return False
    return True

def brute_bad(C,copies=2):
    P=[(i,j,*l,k) for i,cl in enumerate(C) for k in range(copies) for j,l in enumerate(cl)]
    T=[]
    for i,j,h,s,u,x,k in P:
        t=('v',i,k,x) if x in V else ('g',x)
        for c in reversed(u):t=('f',c,t)
        T.append(t)
    adj=[[j for j in range(i+1,len(P)) if partner(P[i][:-1],P[j][:-1])] for i in range(len(P))]
    def search(mask,eqs):
        if not mask:return False
        i=(mask&-mask).bit_length()-1; rest=mask^(1<<i)
        if search(rest,eqs):return True
        for j in adj[i]:
            if rest&(1<<j):
                e=eqs+[(T[i],T[j])]
                if not unify(e) or search(rest^(1<<j),e):return True
        return False
    return search((1<<len(P))-1,[])

def main():
    rng=random.Random(673)
    alphabet=list(product(range(2),range(2),['','a','b','aa','ab','ba','bb'],'xycd'))
    counts=Counter()
    for _ in range(5000):
        C=[[rng.choice(alphabet) for _ in range(rng.randrange(1,4))] for _ in range(2)]
        a,b=graph_bad(C),brute_bad(C)
        assert a==b,(C,a,b)
        counts[a,b]+=1
    print('5000 random cases:',counts)
    assert counts=={(False,False):4798,(True,True):202}
    clash=[[(0,1,'','x'),(1,1,'','x')],[(0,0,'a','y')],[(1,0,'b','y')]]
    assert graph_bad(clash) and brute_bad(clash,1)
    same=[*clash[:2],[(1,0,'a','y')]]
    assert not graph_bad(same) and not brute_bad(same,2)
    print('Explicit equal-depth prefix clash and positive control passed')
if __name__=='__main__': main()
