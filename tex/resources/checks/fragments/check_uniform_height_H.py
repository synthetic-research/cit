"""D6 fixed-height saturation versus bounded concrete assignment search.
Python standard library only. Seed 676; height bounds 0, 1.
"""
from itertools import product
from collections import Counter
import random

def isvar(t):return isinstance(t,str) and t.startswith('v')
def varset(t):
    if isvar(t):return {t}
    if isinstance(t,tuple):return varset(t[0])|varset(t[1])
    return set()
def ht(t):return 1+max(map(ht,t)) if isinstance(t,tuple) else 0
def ev(t,s):
    return s[t] if isvar(t) else tuple(ev(u,s) for u in t) if isinstance(t,tuple) else t
def rename(t,i):
    if isvar(t):return ('v',i,t)
    if isinstance(t,tuple):return ('p',rename(t[0],i),rename(t[1],i))
    return ('c',t)
def unify(eqs):
    s={}
    def walk(x):
        while x[0]=='v' and x in s:x=s[x]
        return x
    def occurs(x,t):
        t=walk(t)
        return x==t or (t[0]=='p' and any(occurs(x,u) for u in t[1:]))
    eqs=list(eqs)
    while eqs:
        a,b=map(walk,eqs.pop())
        if a==b:continue
        if a[0]!='v' and b[0]=='v':a,b=b,a
        if a[0]=='v':
            if occurs(a,b):return False
            s[a]=b
        elif a[0]==b[0]=='p':eqs.extend(zip(a[1:],b[1:]))
        else:return False
    return True
def partner(a,b):
    return a[0]==b[0] and a[1]!=b[1] and unify([(rename(a[2],0),rename(b[2],1))])
def constants(t):
    return set() if isvar(t) else constants(t[0])|constants(t[1]) if isinstance(t,tuple) else {t}
def domain(C,d):
    D=set().union({'nil'},*(constants(t) for cl in C for _,_,t in cl))
    for _ in range(d):D |= set(product(D,D))
    return sorted(D,key=repr)
def domains(C,d):
    D=domain(C,d)
    Vs=[sorted(set().union(*(varset(t) for _,_,t in cl))) for cl in C]
    A=[[tuple(ev(t,dict(zip(vs,x))) for _,_,t in cl) for x in product(D,repeat=len(vs))
        if all(ht(ev(t,dict(zip(vs,x))))<=d for _,_,t in cl)] for cl,vs in zip(C,Vs)]
    return A
def sat_bound(C,d):
    A=domains(C,d)
    P=[(i,p) for i,cl in enumerate(C) for p in range(len(cl))]
    adj={a:[b for b in P if partner(C[a[0]][a[1]],C[b[0]][b[1]])] for a in P}
    S={(i,p):{frozenset(range(len(A[i])))} for i,cl in enumerate(C) for p in range(-1,len(cl))}
    if any(not a for a in A):return False
    while True:
        change=False
        for (i,p),R in S.items():
            cur={frozenset(range(len(A[i])))}
            for q in range(len(C[i])):
                if q==p:continue
                options=set(cur)
                for j,r in adj[i,q]:
                    for B in list(S[j,r]):
                        vals={A[j][b][r] for b in B}
                        pre=frozenset(a for a,x in enumerate(A[i]) if x[q] in vals)
                        for T in cur:
                            I=T & pre
                            if not I:return False
                            options.add(I)
                cur=options
            if not cur<=R:R.update(cur);change=True
        if not change:return True
def brute_bound(C,d,copies=2):
    A=domains(C,d)
    if any(not a for a in A):return False
    P=[(i,k,p) for i,cl in enumerate(C) for k in range(copies) for p in range(len(cl))]
    adj=[[j for j in range(i+1,len(P)) if partner(C[P[i][0]][P[i][2]],C[P[j][0]][P[j][2]])] for i in range(len(P))]
    def satisf(L):
        inst=sorted({P[a][:2] for a,b in L}|{P[b][:2] for a,b in L})
        s={}
        def go(k):
            if k==len(inst):return True
            i=inst[k]
            for a in A[i[0]]:
                s[i]=a
                if all(P[x][:2] not in s or P[y][:2] not in s or s[P[x][:2]][P[x][2]]==s[P[y][:2]][P[y][2]] for x,y in L):
                    if go(k+1):return True
                del s[i]
            return False
        return go(0)
    def rec(mask,L):
        if not mask:return True
        i=(mask&-mask).bit_length()-1; rest=mask^(1<<i)
        for j in adj[i]:
            if rest&(1<<j):
                l=L+[(i,j)]
                if not satisf(l) or not rec(rest^(1<<j),l):return False
        return rec(rest,L)
    return rec((1<<len(P))-1,[])
def main():
    C1=[[(0,1,'vx'),(0,1,('vx','c'))],[(0,0,'vy')]]
    C2=[[(0,0,'vx'),(0,1,('c','vx'))]]
    C3=[[(0,1,'vx'),(1,1,'vx')],[(0,0,('c','vy'))],[(1,0,('nil','vz'))]]
    assert [sat_bound(C1,d) for d in range(2)]==[False,True]
    assert [sat_bound(C2,d) for d in range(2)]==[False,False]
    assert [sat_bound(C3,d) for d in range(2)]==[False,False]
    rng=random.Random(676);counts=Counter()
    terms=['vx','vy','c','nil',('vx','vy'),('c','vx'),('vx','vx'),('c','nil')]
    for _ in range(300):
        C=[[(rng.randrange(2),rng.randrange(2),rng.choice(terms)) for _ in range(rng.randrange(1,3))] for _ in range(2)]
        for d in range(2):
            a,b=sat_bound(C,d),brute_bound(C,d)
            counts[d,a,b]+=1
            # Bounded oracle can miss larger counterexamples, but cannot refute a true universal certificate.
            assert not a or b,(C,d)
    print(counts)
    assert counts=={(1,True,True):288,(0,False,False):264,(0,True,True):36,(1,False,False):12}
if __name__=='__main__':main()
