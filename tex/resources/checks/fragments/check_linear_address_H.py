"""D8: address reachability vs independent concrete quotient unification.
Uses a finite cutoff justified by the address pumping theorem.
"""
from collections import deque, Counter
from itertools import product
import random

V=lambda t:isinstance(t,str) and t.startswith('v')
def nodes(t,w=''):
    yield w,t
    if isinstance(t,tuple):
        yield from nodes(t[0],w+'0');yield from nodes(t[1],w+'1')
def lab(t):return None if V(t) else 'pair' if isinstance(t,tuple) else ('constant',t)
def rename(t,i):
    if V(t):return ('v',i,t)
    if isinstance(t,tuple):return ('p',rename(t[0],i),rename(t[1],i))
    return ('c',t)
def minheight(terms,eqs):
    ids={}; parent=[]; labels={}; child={}
    def intern(t):
        if t in ids:return ids[t]
        k=len(parent);ids[t]=k;parent.append(k)
        if t[0]=='c':labels[k]=t
        if t[0]=='p':labels[k]=('p',);child[k]=tuple(intern(x) for x in t[1:])
        return k
    roots=[intern(t) for t in terms];todo=[(intern(a),intern(b)) for a,b in eqs]
    def root(i):
        while parent[i]!=i: i=parent[i]
        return i
    while todo:
        a,b=map(root,todo.pop())
        if a==b:continue
        la,lb=labels.get(a),labels.get(b)
        if la is not None and lb is not None and la!=lb:return None
        if a in child and b in child:todo.extend(zip(child[a],child[b]))
        parent[b]=a
        if la is None and lb is not None:labels[a]=lb
        if a not in child and b in child:child[a]=child[b]
    adj={root(i):tuple(map(root,ch)) for i,ch in child.items()}
    active=set();memo={}
    def height(i):
        if i in active:raise ValueError
        if i in memo:return memo[i]
        active.add(i)
        h=1+max(map(height,adj[i])) if i in adj else 0
        active.remove(i);memo[i]=h;return h
    try:return max(map(height,map(root,roots)),default=0)
    except ValueError:return None

def partner(a,b):
    if a[0]!=b[0] or a[1]==b[1]:return False
    x,y=rename(a[2],0),rename(b[2],1)
    return minheight([x,y],[(x,y)]) is not None

def automaton(C):
    P=[(i,j,h,s,t) for i,cl in enumerate(C) for j,(h,s,t) in enumerate(cl)]
    n=len(P);adj=[[] for _ in range(2*n)];rigid={};L=0
    occ=[]
    for i,p in enumerate(P):
        pairs=list(nodes(p[-1]));L=max(L,max(len(w) for w,t in pairs));xs=[(t,w) for w,t in pairs if V(t)];assert len(xs)==len(dict(xs));occ.append(dict(xs))
        for w,t in pairs:
            if lab(t) is not None:rigid[i,w]=lab(t)
    for i,p in enumerate(P):
        for j,q in enumerate(P):
            if partner(p[2:],q[2:]):adj[2*i].append((2*j+1,'id',''))
            if i!=j and p[0]==q[0]:
                for x in occ[i].keys()&occ[j].keys():
                    u,v=occ[i][x],occ[j][x]
                    ops=[('pop',a) for a in u]+[('push',a) for a in reversed(v)] or [('id','')]
                    a=2*i+1
                    for k,(op,ch) in enumerate(ops):
                        b=2*j if k==len(ops)-1 else len(adj)
                        if b==len(adj):adj.append([])
                        adj[a].append((b,op,ch));a=b
    return P,adj,rigid,L

def decision(C):
    P,adj,rigid,L=automaton(C);M=len(adj);B=L+M
    for (i,w),label in rigid.items():
        seen={(2*i,w)};todo=deque(seen)
        while todo:
            a,u=todo.popleft()
            if len(u)>B:return False,B+1,'pump'
            if a<2*len(P) and a%2==1 and (a//2,u) in rigid and rigid[a//2,u]!=label:return False,B+1,'clash'
            for b,op,ch in adj[a]:
                if op=='pop':
                    if not u.startswith(ch):continue
                    v=u[1:]
                elif op=='push':v=ch+u
                else:v=u
                z=b,v
                if z not in seen:seen.add(z);todo.append(z)
    return True,B+1,'ok'

def brute(C,copies=2):
    P=[(i,k,j,lit) for i,cl in enumerate(C) for k in range(copies) for j,lit in enumerate(cl)]
    T=[rename(lit[2],(i,k)) for i,k,j,lit in P];n=len(P)
    adj=[[j for j in range(i+1,n) if partner(P[i][-1],P[j][-1])] for i in range(n)]
    hmax=minheight(T,[])
    def rec(mask,eqs):
        nonlocal hmax
        if not mask:return True
        i=(mask&-mask).bit_length()-1;rest=mask^(1<<i)
        if not rec(rest,eqs):return False
        for j in adj[i]:
            if rest&(1<<j):
                E=eqs+[(T[i],T[j])];h=minheight(T,E)
                if h is None:return False
                hmax=max(hmax,h)
                if not rec(rest^(1<<j),E):return False
        return True
    return rec((1<<n)-1,[]),hmax

def main():
    rng=random.Random(678);counts=Counter();mx=0
    def term(depth,available):
        if depth and rng.random()<.5:return (term(depth-1,available),term(depth-1,available))
        if available and rng.random()<.7:
            x=rng.choice(available);available.remove(x);return x
        return rng.choice(['c','d'])
    for _ in range(500):
        C=[[(rng.randrange(2),rng.randrange(2),term(2,['vx','vy','vz'])) for j in range(rng.randrange(1,3))] for i in range(2)]
        a,B,k=decision(C);b,h=brute(C);assert not a or (b and h<=B),(C,a,b,h,B)
        counts[a,b,k]+=1
        if a:mx=max(mx,h)
    print('500 random programmes:',dict(counts),'max observed height of positive',mx)
    examples=[([(0,0,('vx','vy')),(0,1,(('vx','vy'),'vz'))],False), ([(0,0,(('vx','vy'),'vz')),(0,1,('vu',('vx','vy')))],True)]
    for cl,expected in examples:
        a,B,k=decision([cl]);b,h=brute([cl]);assert a==expected==b,(cl,a,b,k)
        print('control:',expected,k,'bound',B,'observed',h)
if __name__=='__main__':main()
