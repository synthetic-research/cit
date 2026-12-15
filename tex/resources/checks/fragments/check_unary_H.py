"""D2 bounded cross-check: weighted position graph vs concrete unification.
Run python3 check_unary_H.py (Python standard library only).
"""
import random
import itertools
import math
from collections import Counter

def partner(p,q):
    _,_,head,sg,k,t=p; _,_,head2,sg2,l,u=q
    if head!=head2 or sg==sg2:return False
    if t in ('c','d') and u in ('c','d'):return k==l and t==u
    if t in ('c','d'):return k>=l
    if u in ('c','d'):return l>=k
    return True

def graph_bad(C):
    P=[(i,j,*lit) for i,cl in enumerate(C) for j,lit in enumerate(cl)]
    n=2*len(P)
    lo=[[math.inf]*n for _ in range(n)]; hi=[[-math.inf]*n for _ in range(n)]
    for i in range(n):lo[i][i]=hi[i][i]=0
    for i,p in enumerate(P):
        for j,q in enumerate(P):
            if partner(p,q):lo[2*i][2*j+1]=hi[2*i][2*j+1]=p[-2]-q[-2]
            if i!=j and p[0]==q[0] and p[-1]==q[-1] and p[-1] in ('x','y'):
                lo[2*i+1][2*j]=hi[2*i+1][2*j]=0
    for k in range(n):
        for i in range(n):
            for j in range(n):
                lo[i][j]=min(lo[i][j],lo[i][k]+lo[k][j])
                hi[i][j]=max(hi[i][j],hi[i][k]+hi[k][j])
    if any(lo[i][i]<0 or hi[i][i]>0 for i in range(n)):return True
    for i,p in enumerate(P):
        if p[-1] not in ('c','d'):continue
        for j,q in enumerate(P):
            l,h=lo[2*i][2*j+1],hi[2*i][2*j+1]
            if l==math.inf:continue
            if q[-1] in ('c','d'):
                if p[-1]!=q[-1] or l!=0 or h!=0:return True
            elif l<0:return True
    return False

def unify(eqs):
    subs={}
    def walk(t):
        if t[0]=='v' and t in subs:return walk(subs[t])
        return t
    def occurs(v,t):
        t=walk(t)
        return t==v or (t[0]=='s' and occurs(v,t[1]))
    eqs=list(eqs)
    while eqs:
        a,b=map(walk,eqs.pop())
        if a==b:continue
        if a[0]!='v' and b[0]=='v':a,b=b,a
        if a[0]=='v':
            if occurs(a,b):return False
            subs[a]=b
        elif a[0]==b[0]=='s':eqs.append((a[1],b[1]))
        else:return False
    return True

def brute_bad(C,copies=2):
    P=[(i,j,head,sg,k,t,copy) for i,cl in enumerate(C) for copy in range(copies) for j,(head,sg,k,t) in enumerate(cl)]
    T=[]
    for i,j,head,sg,k,t,copy in P:
        term=('v',i,copy,t) if t in ('x','y') else ('g',t)
        for _ in range(k):term=('s',term)
        T.append(term)
    adj=[[j for j in range(i+1,len(P)) if partner(P[i][:-1],P[j][:-1])] for i in range(len(P))]
    def rec(mask,eqs):
        if not mask:return False
        i=(mask&-mask).bit_length()-1; rest=mask^(1<<i)
        if rec(rest,eqs):return True
        for j in adj[i]:
            if rest&(1<<j):
                e=eqs+[(T[i],T[j])]
                if not unify(e) or rec(rest^(1<<j),e):return True
        return False
    return rec((1<<len(P))-1,[])

if __name__=="__main__":
    rng=random.Random(672)
    alphabet=list(itertools.product(range(2),range(2),range(3),'xycd'))
    cases=[[[rng.choice(alphabet) for _ in range(rng.randrange(1,3))] for _ in range(2)] for _ in range(3000)]
    counts=Counter((graph_bad(c),brute_bad(c)) for c in cases)
    print(counts)
    assert counts == {(False,False):2935,(True,True):65}
