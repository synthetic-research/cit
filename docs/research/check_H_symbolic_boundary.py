"""D23: symbolic boundary saturation vs finite-ground-domain saturation.
Standard library. The latter is an independent implementation of D6.
"""
from itertools import product
from collections import Counter
import random

def V(*x):return ('v',*x)
def P(a,b):return ('p',a,b)
def iv(t):return isinstance(t,tuple) and t[0]=='v'
def ip(t):return isinstance(t,tuple) and t[0]=='p'
def vars(t):return {t} if iv(t) else vars(t[1])|vars(t[2]) if ip(t) else set()
def ht(t):return 1+max(ht(t[1]),ht(t[2])) if ip(t) else 0
def ren(t,k):return V(k,t) if iv(t) else P(ren(t[1],k),ren(t[2],k)) if ip(t) else t
def canon(t):
    m={}
    def f(t):return m.setdefault(t,V(len(m))) if iv(t) else P(f(t[1]),f(t[2])) if ip(t) else t
    return f(t)
def mgu(E):
    S={};E=list(E)
    def f(t):return f(S[t]) if iv(t) and t in S else P(f(t[1]),f(t[2])) if ip(t) else t
    while E:
        a,b=map(f,E.pop())
        if a==b:continue
        if iv(b) and not iv(a):a,b=b,a
        if iv(a):
            if a in vars(b):return None
            S[a]=b
        elif ip(a) and ip(b):E.extend(zip(a[1:],b[1:]))
        else:return None
    return f

def quotient_height(terms,eqs):
    ids={};ch={};lab={}
    def intern(t):
        if t in ids:return ids[t]
        i=len(ids);ids[t]=i
        if ip(t):ch[i]=(intern(t[1]),intern(t[2]));lab[i]=('pair',)
        elif not iv(t):lab[i]=('constant',t)
        return i
    roots=[intern(t) for t in terms];links=[(intern(a),intern(b)) for a,b in eqs]
    par=list(range(len(ids)))
    def r(x):
        while par[x]!=x:x=par[x]
        return x
    def join(a,b):
        a,b=r(a),r(b)
        if a==b:return False
        par[a]=b;return True
    for a,b in links:join(a,b)
    while True:
        seen={};change=False
        for i,cs in ch.items():
            j=r(i)
            if j in seen:
                for a,b in zip(cs,seen[j]):change|=join(a,b)
            else:seen[j]=cs
        if not change:break
    L={};C={}
    for i,a in lab.items():
        j=r(i)
        if j in L and L[j]!=a:return None
        L[j]=a
        if i in ch:C[j]=tuple(map(r,ch[i]))
    memo={};active=set()
    def h(i):
        if i in active:raise ValueError
        if i in memo:return memo[i]
        active.add(i);v=1+max(map(h,C[i])) if i in C else 0
        active.remove(i);memo[i]=v;return v
    try:return max((h(r(i)) for i in roots),default=0)
    except ValueError:return None

def table(C):
    ports=[(i,p) for i,c in enumerate(C) for p in range(len(c))];R={a:[] for a in ports}
    for a,b in product(ports,repeat=2):
        h,s,t=C[a[0]][a[1]];j,z,u=C[b[0]][b[1]]
        if h==j and s!=z:
            x,y=ren(t,0),ren(u,1)
            if quotient_height([x,y],[(x,y)]) is not None:R[a].append(b)
    return R

def witness(C,T,U=None):
    roots=[];E=[];n=0
    def visit(t):
        nonlocal n
        i,p,children=t;k=n;n+=1
        a=[ren(x,k) for _,_,x in C[i]];roots.extend(a)
        for q,v in children:E.append((a[q],visit(v)))
        return a[p] if p>=0 else None
    a=visit(T)
    if U is not None:E.append((a,visit(U)))
    return quotient_height(roots,E)

def instance(general,specific):
    # Is specific an instance of general? Treat variables in specific as rigid.
    seen={}
    def f(a,b):
        if iv(a):
            if a in seen:return seen[a]==b
            seen[a]=b;return True
        if ip(a):return ip(b) and f(a[1],b[1]) and f(a[2],b[2])
        return a==b
    return f(general,specific)

def symbolic(C,R,d,prune=False):
    S={a:{} for a in R};rounds=0;peak=0
    # A state is (clause, reserved port); witness stores its rooted tree.
    while True:
        rounds+=1;N={a:dict(x) for a,x in S.items()}
        for (i,p) in S:
            c=C[i];opts=[];qs=[q for q in range(len(c)) if q!=p]
            for q in qs:
                opts.append([None]+[(pat,t) for b in R[i,q] for pat,t in S[b].items()])
            for chosen in product(*opts):
                E=[];children=[]
                for q,x in zip(qs,chosen):
                    if x is not None:
                        pat,t=x;E.append((ren(c[q][2],'root'),ren(pat,q)));children.append((q,t))
                T=(i,p,tuple(children));f=mgu(E)
                if f is None:
                    assert witness(C,T) is None;return False,rounds,'local clash',len(S),peak
                pat=canon(f(ren(c[p][2],'root')));h=ht(pat)
                if h>d:
                    v=witness(C,T);assert v is not None and v>d
                    return False,rounds,'summary height',len(S),max(peak,h)
                N[i,p].setdefault(pat,T);peak=max(peak,h)
        if prune:
            N={a:{p:t for p,t in D.items() if not any(p!=q and instance(p,q) for q in D)} for a,D in N.items()}
        for a,bs in R.items():
            for b in bs:
                for (p,T),(q,U) in product(N[a].items(),N[b].items()):
                    x,y=ren(p,0),ren(q,1);f=mgu([(x,y)])
                    if f is None:
                        assert witness(C,T,U) is None;return False,rounds,'join clash',len(S),peak
                    h=ht(f(x));peak=max(peak,h)
                    if h>d:
                        v=witness(C,T,U);assert v is not None and v>d
                        return False,rounds,'join height',len(S),peak
        if all(N[a].keys()==S[a].keys() for a in S):return True,rounds,'stable',sum(map(len,N.values())),peak
        S=N

def domain(C,R,d):
    # D6 finite-domain saturation of sets of root assignments, including no-parent.
    const={'nil'}
    def collect(t):
        if ip(t):collect(t[1]);collect(t[2])
        elif not iv(t):const.add(t)
    for c in C:
        for _,_,t in c:collect(t)
    D=set(const)
    for _ in range(d):D=const|{P(a,b) for a,b in product(D,repeat=2)}
    A=[]
    for c in C:
        vs=sorted(set().union(*(vars(t) for _,_,t in c)),key=repr);rows=set()
        for values in product(D,repeat=len(vs)):
            s=dict(zip(vs,values))
            def f(t):return s[t] if iv(t) else P(f(t[1]),f(t[2])) if ip(t) else t
            row=tuple(f(t) for _,_,t in c)
            if all(ht(t)<=d for t in row):rows.add(row)
        if not rows:return False
        A.append(frozenset(rows))
    S={(i,p):{A[i]} for i,c in enumerate(C) for p in range(-1,len(c))}
    while True:
        N={a:set(x) for a,x in S.items()}
        for (i,p) in S:
            cur={A[i]}
            for q in range(len(C[i])):
                if q==p:continue
                opts={A[i]}
                for j,r in R[i,q]:
                    for T in S[j,r]:
                        values={a[r] for a in T};opts.add(frozenset(a for a in A[i] if a[q] in values))
                cur={x&y for x in cur for y in opts}
                if frozenset() in cur:return False
            N[i,p]|=cur
        if N==S:return True
        S=N

def main():
    rng=random.Random(692);ct=Counter();maxstates=0;maxrounds=0
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.55 else rng.choice([V('x'),V('y'),'c','d'])
    for _ in range(400):
        C=[[(rng.randrange(2),rng.randrange(2),term(1)) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,4))];R=table(C)
        for d in (0,1):
            a,n,k,s,h=symbolic(C,R,d);b=domain(C,R,d);aa,nn,kk,ss,hh=symbolic(C,R,d,True);assert a==b==aa,(C,d,a,b,k,aa,kk)
            if a:assert h==hh
            if a:ct['pruned states saved']+=s-ss
            ct[d,k]+=1;maxrounds=max(maxrounds,n)
            if a:maxstates=max(maxstates,s);assert h<=d
    print('800 three-way symbolic/pruned/D6 comparisons:',dict(ct),'max rounds',maxrounds,'max stable patterns',maxstates)
    x,y,z=V('x'),V('y'),V('z')
    controls=[('recurrent incomparable supports',[[('a',0,P(x,P(x,y))),('a',1,P(x,P(x,z)))]],2),('alternative partner constraints',[[('a',1,P(x,x))],[('a',0,P('c',y))],[('a',0,P(z,'d'))]],1),('tree clash',[[('a',1,x),('b',1,x)],[('a',0,'c')],[('b',0,'d')]],None),('cyclic growth',[[('a',0,x),('a',1,P(x,'c'))]],None),('matched-root height beyond free summaries',[[('a',1,P(x,'c'))],[('a',0,P(P(y,z),'c'))]],2)]
    for name,C,b in controls:
        R=table(C)
        if b is not None:
            a,n,k,s,h=symbolic(C,R,b);assert a and h==b,(name,a,n,k,h)
            assert not symbolic(C,R,b-1)[0]
            print(name,'minimum bound',b,'patterns',s,'rounds',n)
        else:
            print(name, symbolic(C,R,4));assert not symbolic(C,R,4)[0]
    # Matched-root height can exceed both individual pattern heights: (x,(x,c)) vs ((y,d),z).
    C=[[('a',1,P(x,P(x,'c')))],[('a',0,P(P(y,'d'),z))]];R=table(C)
    assert not symbolic(C,R,2)[0] and symbolic(C,R,3)[0]
    print('join-only increase: each free pattern height 2, matched minimum 3')
if __name__=='__main__':main()
