"""D37 shallow stack compiler; finite quotient comparisons only."""
from check_H_frames import V,P,iv,ip,ht,vs,ren,quotient
from check_H_normal_form import codec,height,sample
from check_H_equality_reflector import table,legal
from collections import Counter
import random

def size(t):return 1+size(t[1])+size(t[2]) if ip(t) else 1

def compile(C):
    R=table(C);D=[];chains=[];emit={};info={};caps=[];ad={};rev={}
    a,b,r,x,y,s,t=map(V,'abrxyst')
    def state(A,R,B):return P(P(A,R),B)
    base=state(a,r,b)
    for i,c in enumerate(C):
        xs=list(dict.fromkeys(v for _,_,t0 in c for v in vs(t0)));chain=[]
        def add(inp,out,extra=None):
            j=len(chain);k=len(D);chain.append(k);info[k]=(i,j);l=[]
            if inp is not None:l.append((('state',i,j-1),0,inp))
            if out is not None:l.append((('state',i,j),1,out))
            if extra is not None:l.append(extra)
            D.append(l);return k
        add(None,base)
        for _ in reversed(xs):add(base,state(P(x,a),r,b))
        def build(t0):
            if iv(t0):
                j=xs.index(t0)
                for _ in range(j):add(state(P(x,a),r,b),state(a,r,P(x,b)))
                k=add(state(P(x,a),r,b),state(P(x,a),y,b),('eq',1,P(x,y)));caps.append((k,2))
                for _ in range(j):add(state(a,r,P(x,b)),state(P(x,a),r,b))
                add(base,state(a,y,P(r,b)))
            else:
                assert ip(t0);build(t0[1]);build(t0[2]);add(state(a,r,P(y,P(x,b))),state(a,r,P(P(x,y),b)))
        for p,(h,sg,t0) in enumerate(c):
            build(t0);k=add(state(a,r,P(x,b)),base,(('ext',i,p),sg,x));emit[i,p]=(k,2)
        add(base,None);chains.append(chain)
    cap=len(D);D.append([('eq',0,P(x,x))])
    for p,qs in R.items():
        for q in qs:
            k=len(D);ad[p,q]=k;rev[k]=(p,q);i,j=p;sg=C[i][j][1]
            D.append([(('ext',i,j),1-sg,x),(('edge',*sorted((p,q))),sg,x)])
    return D,R,chains,emit,info,set(caps),cap,ad,rev

def complete(C,compiled,types,L):
    D,R,chains,emit,info,caps,cap,ad,rev=compiled
    ts=types[:];ls=L[:];A={a:b for a,b in ls};A.update({b:a for a,b in ls})
    def link(a,b):
        assert a not in A and b not in A;ls.append((a,b));A[a]=b;A[b]=a
    def new(k):i=len(ts);ts.append(k);return i
    # Attach dangling adapters to fresh emission copies before completing intervals.
    for i,k in enumerate(types):
        if k in rev and (i,0) not in A:
            p,_=rev[k];j,q=emit[p];link((i,0),(new(j),q))
    starts=[]
    for i,k in enumerate(ts[:]):
        if k not in info:continue
        typ,j=info[k]
        if j==0 or (i,0) not in A:starts.append(i)
    T=[];owner={};ports={}
    for i in starts:
        typ,j=info[ts[i]];chain=chains[typ];actual={j:i};u=i
        # Follow only actual state links, not external/cap links.
        while j<len(chain)-1:
            p=0 if j==0 else 1
            if (u,p) not in A:break
            v,q=A[u,p];assert q==0 and ts[v]==chain[j+1];j+=1;actual[j]=v;u=v
        for j,k in enumerate(chain):
            if j not in actual:actual[j]=new(k)
        for j in range(len(chain)-1):
            a=(actual[j],0 if j==0 else 1);b=(actual[j+1],0)
            if a not in A:link(a,b)
            else:assert A[a]==b
        o=len(T);T.append(typ)
        for j,u in actual.items():assert u not in owner;owner[u]=o
        for p in range(len(C[typ])):
            k,q=emit[typ,p];ports[actual[info[k][1]],q]=(o,p)
    assert all(i in owner for i,k in enumerate(ts) if k in info)
    for i,k in enumerate(ts[:]):
        if (k,2) in caps and (i,2) not in A:link((i,2),(new(cap),0))
    G=[]
    for a,b in ls:
        if ts[a[0]] in rev and a[1]==1:
            assert ts[b[0]] in rev and b[1]==1
            G.append((ports[A[a[0],0]],ports[A[b[0],0]]))
        elif ts[b[0]] in rev and b[1]==1:raise AssertionError
    return ts,ls,T,G

def expand(C,compiled,types,L):
    D,R,chains,emit,info,caps,cap,ad,rev=compiled;ts=[];ls=[];ports={}
    for i,k in enumerate(types):
        start=len(ts);ts.extend(chains[k])
        for j in range(len(chains[k])-1):ls.append(((start+j,0 if j==0 else 1),(start+j+1,0)))
        for p in range(len(C[k])):
            u,q=emit[k,p];ports[i,p]=(start+info[u][1],q)
        for j,u in enumerate(chains[k]):
            if (u,2) in caps:ls.append(((start+j,2),(len(ts),0)));ts.append(cap)
    for a,b in L:
        p,q=(types[a[0]],a[1]),(types[b[0]],b[1]);u=len(ts);ts.extend([ad[p,q],ad[q,p]])
        ls.extend([(ports[a],(u,0)),((u,1),(u+1,1)),((u+1,0),ports[b])])
    return ts,ls

def check(C,rng,ct):
    cp=compile(C);D,R,chains,emit,info,caps,cap,ad,rev=cp;S=table(D)
    def cf(t):return iv(t) or ip(t) and cf(t[1]) and cf(t[2])
    assert all(len(c)<=3 and all(ht(t)<=3 and cf(t) for _,_,t in c) for c in D)
    assert [(i,p) for i,c in enumerate(D) for p,(_,_,t) in enumerate(c) if len(vs(t))!=len(set(vs(t)))]==[(cap,0)]
    assert all(max(Counter(v for _,_,t in c for v in vs(t)).values(),default=0)<=3 for c in D)
    for p,qs in R.items():assert set(S[emit[p]])=={(ad[p,q],0) for q in qs}
    J=2*max(sum(size(t) for _,_,t in c) for c in C)+3
    ct['programmes']+=1;ct['max templates']=max(ct['max templates'],len(D))
    types,L=sample(C,R,rng,rng.randrange(1,5));ts,ls=expand(C,cp,types,L);legal(S,ts,ls)
    h,h2=height(C,types,L),height(D,ts,ls);assert (h is None)==(h2 is None)
    if h is not None:assert h<=h2<=h+J
    ct['full soluble' if h is not None else 'full insoluble']+=1
    for a,b in [(ts,[e for e in ls if rng.random()<.98]),sample(D,S,rng,rng.randrange(1,7))]:
        aa,bb,T,G=complete(C,cp,a,b);legal(S,aa,bb);legal(R,T,G)
        h,hp,hc=height(C,T,G),height(D,a,b),height(D,aa,bb)
        assert (h is None)==(hc is None)
        if h is not None:assert h<=hc<=h+J and hp is not None and hp<=hc
        if hp is None:assert h is None
        ct['completed soluble' if h is not None else 'completed insoluble']+=1
        if hp is not None and h is None:ct['strict relaxation']+=1
    return ct

def main():
    rng=random.Random(707);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.5 else rng.choice([V('x'),V('y'),V('z')])
    for _ in range(80):
        C=[[(rng.randrange(2),rng.randrange(2),term(2)) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,4))];check(C,rng,ct)
    print('random:',dict(ct),flush=True)
    x=V('x');y=V('y');z=V('z')
    C=[[('a',0,x),('a',1,P(x,y))]];cp=compile(C);D=cp[0];ts,ls=expand(C,cp,[0],[((0,0),(0,1))]);assert height(D,ts,ls) is None
    # Deliberately deeper and repeated read; source equations force two different variable values.
    C=[[('a',1,P(P(x,y),P(y,P(x,z))))],[('a',0,P(P(P(x,y),z),P(z,P(P(x,y),x))))]]
    cp=compile(C);D=cp[0];ts,ls=expand(C,cp,[0,1],[((0,0),(1,0))]);h=height(C,[0,1],[((0,0),(1,0))]);assert h is not None and height(D,ts,ls)>=h
    print('growth and deep repeated-read controls passed',flush=True)
if __name__=='__main__':main()
