"""D32: fixed-point cavity summaries and delayed D31 interface compression."""
from check_H_frames import V,P,iv,ip,ht,vs,ren,canon,mgu,match,quotient,build,encode
from collections import Counter
import random

def size(t):return 1+size(t[1])+size(t[2]) if ip(t) else 1
def rank(t):return size(t)-len(set(vs(t)))
def ground(t):return 'nil' if iv(t) else P(ground(t[1]),ground(t[2])) if ip(t) else t

def graph_data(C,types,links):
    T={(i,p):ren(t,i) for i,k in enumerate(types) for p,(_,_,t) in enumerate(C[k])}
    E=[(T[a],T[b]) for a,b in links]
    return T,E

def cavity(C,types,links,cap=30,depthcap=7):
    T,E=graph_data(C,types,links);A={}
    for a,b in links:A[a]=b;A[b]=a
    # Incoming messages are separately freshened even for a self-link.
    M={a:canon(T[a]) for a in A};rounds=0;updates=0
    def local(i,M,omit=None):
        eq=[(T[a],ren(M[b],('message',a))) for a,b in A.items() if a[0]==i and a!=omit]
        return mgu(eq)
    for _ in range(cap):
        N={}
        for a in M:
            f=local(a[0],M,a)
            if f is None:return 'failure',rounds,updates,None,None
            q=canon(f(T[a]));assert match(ren(M[a],'old'),q) is not None
            if q!=M[a]:assert rank(q)>rank(M[a]);updates+=1
            if ht(q)>depthcap:return 'cutoff',rounds,updates,None,None
            N[a]=q
        if N==M:
            roots={};values={}
            for i in range(len(types)):
                f=local(i,M)
                if f is None:return 'failure',rounds,updates,None,None
                for a,t in T.items():
                    if a[0]==i:roots[a]=f(t);values[a]=ground(f(t))
            for a,b in links:
                assert canon(roots[a])==canon(roots[b])
                assert values[a]==values[b]
                frame=canon(roots[a])
                for z in (a,b):
                    enc=encode(frame,roots[z]);assert len(vs(enc))==len(set(vs(enc)))
            for i in range(len(types)):
                assert mgu([(t,values[a]) for a,t in T.items() if a[0]==i]) is not None
            return 'stable',rounds,updates,max(map(ht,values.values()),default=0),values
        M=N;rounds+=1
    return 'cutoff',rounds,updates,None,None

def wire(n):
    x,y,z=map(V,'xyz');C=[[('a',1,P(z,z))],[('a',0,P(x,y)),('a',1,P(x,y))],[('a',0,P(z,z))]]
    types=[0]+[1]*n+[2]
    L=[((i,0 if i==0 else 1),(i+1,0)) for i in range(n+1)]
    return C,types,L

def d31_round(terms,L):
    A={a:b for a,b in L};A.update({b:a for a,b in L});out={}
    for i in sorted({a[0] for a in terms}):
        f=mgu([(ren(t,'center'),ren(terms[A[a]],('neighbor',a))) for a,t in terms.items() if a[0]==i and a in A]);assert f is not None
        for a,t in terms.items():
            if a[0]!=i:continue
            v=f(ren(t,'center'))
            if a in A:
                x,y=ren(t,0),ren(terms[A[a]],1);g=mgu([(x,y)]);assert g is not None
                v=encode(canon(g(x)),v)
            out[a]=v
    return out

def main():
    rng=random.Random(701);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.6 else rng.choice([V('x'),V('y'),'c','d'])
    for _ in range(1200):
        C=[[(rng.randrange(2),rng.randrange(2),term(2)) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,5))]
        _,R,_=build(C);types=[rng.randrange(len(C)) for _ in range(rng.randrange(1,9))];A=[(i,p) for i,k in enumerate(types) for p in range(len(C[k]))];rng.shuffle(A);L=[]
        while A:
            a=A.pop();opts=[b for b in A if (types[b[0]],b[1]) in R[types[a[0]],a[1]]]
            if opts and rng.random()<.9:b=rng.choice(opts);A.remove(b);L.append((a,b))
        T,E=graph_data(C,types,L);h=quotient(T.values(),E);s,r,u,d,v=cavity(C,types,L)
        if s=='cutoff' and h is not None:
            ct['soluble retry']+=1;s,r,u,d,v=cavity(C,types,L,cap=100,depthcap=h);assert s=='stable'
        ct[s]+=1;ct['oracle soluble' if h is not None else 'oracle insoluble']+=1
        if s=='stable':
            assert h==d;assert u<=sum(size(v[a])+size(v[b]) for a,b in L);ct['exact height']+=1
            ct['max stable rounds']=max(ct['max stable rounds'],r);ct['max strict updates']=max(ct['max strict updates'],u)
        elif s=='failure':assert h is None
        else:ct['cutoff soluble' if h is not None else 'cutoff insoluble']+=1
    print('random concrete matchings',dict(ct))
    for r in range(26):
        C,types,L=wire(2*r);T,E=graph_data(C,types,L);assert quotient(T.values(),E)==1
        for _ in range(r):T=d31_round(T,L)
        a,b=L[r];assert ip(T[a]) and ip(T[b]);assert len(vs(T[a]))==2 and len(set(vs(T[a])))==1;assert len(vs(T[b]))==2 and len(set(vs(T[b])))==1
        T=d31_round(T,L);assert iv(T[a]) and iv(T[b])
        s,k,u,h,v=cavity(C,types,L,cap=2*r+3);assert s=='stable' and k==2*r and h==1
    print('26 delayed-frame controls: r=0..25; central link nonlinear at r, scalar at r+1; cavity stabilization takes 2r changing rounds, minimum height 1')
    # Stable messages do not recover every MGU equality: swap self-link.
    x,y=V('x'),V('y');C=[[('a',0,P(x,y)),('a',1,P(y,x))]];types=[0];L=[((0,0),(0,1))]
    s,k,u,h,v=cavity(C,types,L);assert s=='stable' and k==0 and h==1
    T,E=graph_data(C,types,L);g=mgu(E);assert len(set(vs(g(T[0,0]))))==1
    print('swap self-link: minimum height correct despite globally stronger variable equality')
    C=[[('a',0,x),('a',1,P(x,'c'))]];s,k,u,h,v=cavity(C,[0],[((0,0),(0,1))]);assert s=='cutoff'
    print('occurs-growth self-link: bounded cavity search inconclusive, independent quotient rejects')
if __name__=='__main__':main()
