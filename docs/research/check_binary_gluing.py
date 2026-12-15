"""Finite witness checks for C4.3; not a universal orthogonality oracle.
Dependency: D31 check_H_frames.py at 4cbe893583dc52e9f61117c8cdce724e5d076146.
"""
from check_H_frames import V,P,ip,ren,quotient
from collections import Counter,defaultdict
import random

def ground(n):
    t='nil'
    for _ in range(n):t=P('nil',t)
    return t

def generalize(t,rng):
    # Equal ground subterms may share one variable across all literal patterns.
    if rng.random()<.35:return V('value',t)
    return P(generalize(t[1],rng),generalize(t[2],rng)) if ip(t) else t

def check(n,m,r,s,rng,ct):
    a,b=ground(n),ground(m);assert a!=b
    A=[generalize(a,rng) for _ in range(r)]
    B=[generalize(b,rng) for _ in range(s)]
    # Each unary test can close a copy of its respective homogeneous clause.
    for C,t in [(A,a),(B,b)]:
        assert quotient(C+[t],[(u,t) for u in C]) is not None
        ct['homogeneous witness checks']+=1
    # s copies of A, r copies of B; one binary test per edge of K_(s,r).
    T={};E=[];adj=defaultdict(set)
    for i in range(s):
        for j,t in enumerate(A):T[('A',i),j]=ren(t,('A',i))
    for j in range(r):
        for i,t in enumerate(B):T[('B',j),i]=ren(t,('B',j))
    for i in range(s):
        for j in range(r):
            k=('test',i,j);T[k,0]=a;T[k,1]=b
            E.extend([((('A',i),j),(k,0)),((('B',j),i),(k,1))])
    assert Counter(p for e in E for p in e)==Counter(T.keys())
    for x,y in E:adj[x[0]].add(y[0]);adj[y[0]].add(x[0])
    todo=[next(iter(adj))];seen=set(todo)
    for x in todo:
        for y in adj[x]-seen:seen.add(y);todo.append(y)
    assert len(seen)==r+s+r*s
    assert quotient(T.values(),[(T[x],T[y]) for x,y in E]) is not None
    ct['complete connected mixed witnesses']+=1
    ct['binary test instances']+=r*s
    ct['largest witness vertices']=max(ct['largest witness vertices'],len(seen))

def main():
    rng=random.Random(709);ct=Counter()
    for r in range(1,9):
        for s in range(1,9):
            for _ in range(4):
                n,m=rng.sample(range(8),2);check(n,m,r,s,rng,ct)
    print(dict(ct))
if __name__=='__main__':main()
