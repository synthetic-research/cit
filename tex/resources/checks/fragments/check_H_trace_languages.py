"""D12: the fixed four-clause two/three-pass trace language.
No external packages. Each argument is (x,x), with one shared x per clause.
Ports 0 (negative) and 1 (positive); S has only 1, F only 0.
"""
from itertools import product
from collections import Counter
import random


def trace(words):
    # Start S; even-numbered pass is left-to-right, odd pass right-to-left.
    # Each word is listed in the actual order in which the visits occur.
    types=['S']; edges=[]
    for i,w in enumerate(words):
        for t in ['C'+b for b in w]+['F' if i%2==0 else 'S']:
            j=len(types)-1
            p,q=(1,0) if i%2==0 else (0,1)
            types.append(t);edges.append((j,p,j+1,q))
    return types,edges


def fold(types, edges, closed):
    parent=list(range(len(types)))
    def root(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]];x=parent[x]
        return x
    def join(x,y):
        x,y=root(x),root(y)
        if types[x]!=types[y]:return False
        parent[x]=y
        return True
    if closed and not join(0,len(types)-1):return False
    while True:
        incidence={};change=False
        for i,p,j,q in edges:
            for v,s,w,t in [(i,p,j,q),(j,q,i,p)]:
                a,b=(root(v),s),(root(w),t)
                if a==b:return False
                if a in incidence:
                    z,r=incidence[a]
                    if r!=t or types[z]!=types[b[0]]:return False
                    if root(z)!=b[0]:
                        if not join(z,b[0]):return False
                        change=True;break
                else:incidence[a]=b
            if change:break
        if not change:return True


def partition_search(types,edges,closed):
    # Independent exhaustive type-respecting partitions of vertices.
    def valid(a):
        if closed and a[0]!=a[-1]:return False
        incidence={}
        for i,p,j,q in edges:
            x,y=(a[i],p),(a[j],q)
            if x==y:return False
            for u,v in [(x,y),(y,x)]:
                if u in incidence and incidence[u]!=v:return False
                incidence[u]=v
        return True
    def go(a):
        i=len(a)
        if i==len(types):return valid(a)
        for k in range(max(a,default=-1)+2):
            if k in a and types[a.index(k)]!=types[i]:continue
            if go(a+[k]):return True
        return False
    return go([])


def main():
    words=[''.join(w) for n in range(6) for w in product('01',repeat=n)]
    ct=Counter();brute=0
    for u,v in product(words,repeat=2):
        t,e=trace([u,v]);want=(u==v[::-1])
        for closed in (False,True):
            got=fold(t,e,closed);assert got==want,(u,v,closed,got)
            ct['two-pass',closed,got]+=1
            if len(u)+len(v)<=4:
                assert partition_search(t,e,closed)==got; brute+=1
    # Three-pass agreement, including empty words and unequal lengths.
    short=[''.join(w) for n in range(3) for w in product('01',repeat=n)]
    for u,v,w in product(short,repeat=3):
        t,e=trace([u,v,w]);want=u==v[::-1]==w
        got=fold(t,e,False);assert got==want,(u,v,w,got)
        ct['three-pass',False,got]+=1
        if len(u)+len(v)+len(w)<=3:
            assert partition_search(t,e,False)==got; brute+=1
    rng=random.Random(681)
    for i in range(1000):
        u=''.join(rng.choices('01',k=rng.randrange(16)))
        v=u[::-1] if rng.random()<.5 else ''.join(rng.choices('01',k=rng.randrange(16)))
        w=u if rng.random()<.5 else ''.join(rng.choices('01',k=rng.randrange(16)))
        t,e=trace([u,v,w]);want=u==v[::-1]==w
        got=fold(t,e,False);assert got==want
        ct['random three-pass',False,got]+=1
    # All accepted matching graphs of this fixed programme satisfy H_1:
    # set every instance variable to nil; every literal is (nil,nil).
    print('folding counts',sorted(ct.items()))
    print('total',sum(ct.values()),'independent exhaustive partitions',brute)


if __name__=='__main__':main()
