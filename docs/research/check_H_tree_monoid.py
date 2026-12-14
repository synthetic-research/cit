"""D14: pure one-variable tree monoid vs ordinary finite-term unification."""
from functools import lru_cache
from collections import deque, Counter
from itertools import product
import random
X='*'
def pair(t):return isinstance(t,tuple)
def size(t):return 1+sum(map(size,t)) if pair(t) else 1
def ht(t):return 1+max(map(ht,t)) if pair(t) else 0
def subs(t):
    yield t
    if pair(t):
        for u in t:yield from subs(u)
def cut(t,u):
    if t==u:return X
    if not pair(t):return None
    a,b=map(lambda s:cut(s,u),t)
    return None if a is None or b is None else (a,b)
@lru_cache(None)
def factors(t):
    if t==X:return ()
    for u in sorted(set(subs(t))-{X},key=lambda a:(size(a),repr(a))):
        q=cut(t,u)
        if q is not None:return factors(q)+(u,)
    raise AssertionError(t)
@lru_cache(None)
def ground(t):
    for u in sorted(set(subs(t)),key=lambda a:(size(a),repr(a))):
        q=cut(t,u)
        if q is not None:return factors(q),u
    raise AssertionError(t)
def plug(p,t):return tuple(plug(s,t) for s in p) if pair(p) else t
def rebuild(w,t):
    for p in reversed(w):t=plug(p,t)
    return t
def term(t):return (factors(t[1]),t[0],False) if isinstance(t,list) else (*ground(t),True)
def rename(t,k):
    if isinstance(t,list):return plug(t[1],('VAR',k,t[0]))
    return t
def isv(t):return isinstance(t,tuple) and len(t)==3 and t[0]=='VAR'
def unify(eqs):
    S={}
    def walk(t):
        while isv(t) and t in S:t=S[t]
        return t
    def occ(x,t):
        t=walk(t);return x==t or (pair(t) and not isv(t) and any(occ(x,s) for s in t))
    todo=list(eqs)
    while todo:
        a,b=map(walk,todo.pop())
        if a==b:continue
        if isv(b) and not isv(a):a,b=b,a
        if isv(a):
            if occ(a,b):return False
            S[a]=b
        elif pair(a) and pair(b):todo.extend(zip(a,b))
        else:return False
    return True
def pref(a,b):return b[:len(a)]==a
def partner(a,b):
    if a[:2]!=(b[0],1-b[1]):return False
    u,x,g=term(a[2]);v,y,h=term(b[2])
    if g and h:return u==v and x==y
    if g:return pref(v,u)
    if h:return pref(u,v)
    return pref(u,v) or pref(v,u)
def decide(C):
    P=[(i,j,l) for i,cl in enumerate(C) for j,l in enumerate(cl)]
    A=[term(l[2]) for i,j,l in P];n=len(P);adj=[[] for _ in range(2*n)]
    for i,(k,p,a) in enumerate(P):
        u,x,g=A[i]
        for j,(l,q,b) in enumerate(P):
            v,y,h=A[j]
            if i!=j and k==l and not g and not h and x==y:adj[2*i+1].append((2*j,0,None))
            if not partner(a,b):continue
            ops=[(1,c) for c in reversed(u[len(v):])] if pref(v,u) else [(-1,c) for c in v[len(u):]]
            s=2*i
            for m,(w,c) in enumerate(ops or [(0,None)]):
                t=2*j+1 if m==len(ops or [(0,None)])-1 else len(adj)
                if t==len(adj):adj.append([])
                adj[s].append((t,w,c));s=t
    M=len(adj);edges=[(i,j,w,c) for i,L in enumerate(adj) for j,w,c in L]
    def dist(start,sign):
        d=[float('inf')]*M if start is not None else [0]*M
        if start is not None:d[start]=0
        for _ in range(M):
            changed=False
            for i,j,w,c in edges:
                if d[i]+sign*w<d[j]:d[j]=d[i]+sign*w;changed=True
            if not changed:return d
        return None
    if dist(None,1) is None or dist(None,-1) is None:return False,'cycle'
    for i,(u,x,g) in enumerate(A):
        if not g:continue
        lo,hi=dist(2*i,1),dist(2*i,-1)
        for j,(v,y,h) in enumerate(A):
            l,r=lo[2*j+1],hi[2*j+1]
            if l==float('inf'):continue
            if h and (x!=y or l!=0 or r!=0):return False,'anchor'
            if not h and l<0:return False,'anchor'
    pops={}
    for i,j,w,c in edges:
        if w==-1:pops.setdefault(i,set()).add(c)
    for j,c in {(j,c) for i,j,w,c in edges if w==1}:
        Q=deque([(j,0)]);seen={(j,0)}
        while Q:
            i,h=Q.popleft()
            if h==0 and any(a!=c for a in pops.get(i,())):return False,'mismatch'
            for k,w,a in adj[i]:
                if 0<=h+w<M and (k,h+w) not in seen:seen.add((k,h+w));Q.append((k,h+w))
    return True,'ok'
def brute(C):
    P=[(i,k,l) for i,cl in enumerate(C) for k in range(2) for l in cl]
    T=[rename(l[2],(i,k)) for i,k,l in P];n=len(P)
    adj=[[j for j in range(i+1,n) if P[i][2][:2]==(P[j][2][0],1-P[j][2][1]) and unify([(rename(P[i][2][2],0),rename(P[j][2][2],1))])] for i in range(n)]
    def rec(mask,eq):
        if not mask:return True
        i=(mask&-mask).bit_length()-1;rest=mask^(1<<i)
        for j in adj[i]:
            if rest&(1<<j):
                e=eq+[(T[i],T[j])]
                if not unify(e) or not rec(rest^(1<<j),e):return False
        return rec(rest,eq)
    return rec((1<<n)-1,[])
@lru_cache(None)
def trees(n):
    if n==1:return (X,)
    return tuple((a,b) for k in range(1,n) for a in trees(k) for b in trees(n-k))
def main():
    alltrees=[t for n in range(1,9) for t in trees(n)]
    for t in alltrees:
        f=factors(t);assert rebuild(f,X)==t
        for u in set(subs(t)):
            q=cut(t,u)
            if q is not None:assert factors(q)+factors(u)==f
    print('factorization checks:',len(alltrees),'trees')
    rng=random.Random(683);ct=Counter();ps=0
    def randomtree(d,leaf):return (randomtree(d-1,leaf),randomtree(d-1,leaf)) if d and rng.random()<.65 else leaf()
    for _ in range(2000):
        C=[[(rng.randrange(2),rng.randrange(2),[rng.choice('xy'),randomtree(3,lambda:X)] if rng.random()<.8 else randomtree(3,lambda:rng.choice('cd'))) for j in range(rng.randrange(1,4))] for i in range(2)]
        L=[l for cl in C for l in cl]
        for a,b in product(L,repeat=2):
            expected=a[:2]==(b[0],1-b[1]) and unify([(rename(a[2],0),rename(b[2],1))])
            assert partner(a,b)==expected,(a,b);ps+=1
        a,k=decide(C);b=brute(C);assert not a or b,(C,a,b,k);ct[a,b,k]+=1
    print('partner checks:',ps,'random programmes:',ct)
    A=(X,X);B=(X,(X,X))
    controls=[([[(0,0,['x',X]),(0,1,['x',A])]],False),([[(0,1,['x',X]),(1,1,['x',X])],[(0,0,['y',A])],[(1,0,['z',B])]],False),([[(0,0,['x',A]),(0,1,['x',A])]],True),([[(0,1,['x',A]),(1,1,['x',X])],[(0,0,('c','c'))],[(1,0,'d')]],False)]
    for C,want in controls:
        a,k=decide(C);assert a==brute(C)==want;print('control',a,k)
if __name__=='__main__':main()
