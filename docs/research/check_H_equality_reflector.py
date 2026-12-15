"""D36: one nonlinear unary reflector; actual finite tests only.
Uses D31's independent quotient and D35's split/codec routines.
"""
from check_H_frames import V,P,iv,ip,ht,vs,ren,quotient,mgu
from check_H_normal_form import split,expand,collapse,height,codec,sample
from collections import defaultdict,Counter
from itertools import product
import random


def table(C):
    by=defaultdict(list);R={}
    for i,c in enumerate(C):
        for p,(h,s,t) in enumerate(c):by[h,s].append((i,p,t));R[i,p]=[]
    for i,c in enumerate(C):
        for p,(h,s,t) in enumerate(c):
            for j,q,u in by[h,1-s]:
                if quotient([ren(t,0),ren(u,1)],[(ren(t,0),ren(u,1))]) is not None:R[i,p].append((j,q))
    return R


def transform(C,R):
    D=[];n=len(C);caps=[];ad={};rev={}
    for i,c in enumerate(C):
        X=defaultdict(list);k=0
        def lin(t):
            nonlocal k
            if iv(t):
                z=V('occ',k);k+=1;X[t].append(z);return z
            assert ip(t);return P(lin(t[1]),lin(t[2]))
        b=[(('base',i,p),s,lin(t)) for p,(h,s,t) in enumerate(c)]
        for xs in X.values():
            for a,z in zip(xs,xs[1:]):b.append(('eq',1,P(a,z)))
        caps.append(list(range(len(c),len(b))));D.append(b)
    z=V('z');D.append([('eq',0,P(z,z))]);cap=n
    for p,bs in R.items():
        for q in bs:
            i,j=p;s=C[i][j][1];x=V('wire');k=len(D)
            ad[p,q]=k;rev[k]=(p,q)
            D.append([(('base',i,j),1-s,x),(('edge',*sorted((p,q))),s,x)])
    return D,cap,caps,ad,rev


def full(C,types,L,cap,caps,ad):
    ts=types[:];ls=[]
    for i,k in enumerate(types):
        for p in caps[k]:ls.append(((i,p),(len(ts),0)));ts.append(cap)
    for a,b in L:
        p,q=(types[a[0]],a[1]),(types[b[0]],b[1]);i=len(ts);ts.extend([ad[p,q],ad[q,p]])
        ls.extend([(a,(i,0)),((i,1),(i+1,1)),((i+1,0),b)])
    return ts,ls


def complete(C,D,types,L,cap,caps,rev):
    ts=types[:];ls=L[:];A={a:b for a,b in L};A.update({b:a for a,b in L})
    # Every dangling adapter receives its own fresh base.
    for i,k in enumerate(types):
        if k in rev and (i,0) not in A:
            (j,p),_=rev[k];b=(len(ts),p);ts.append(j);ls.append(((i,0),b));A[i,0]=b;A[b]=(i,0)
    for i,k in enumerate(ts[:]):
        if k>=cap:continue
        for p in caps[k]:
            if (i,p) not in A:
                b=(len(ts),0);ts.append(cap);ls.append(((i,p),b));A[i,p]=b;A[b]=(i,p)
    bases=[i for i,k in enumerate(ts) if k<cap];mp={i:j for j,i in enumerate(bases)};T=[ts[i] for i in bases];E=[]
    for a,b in ls:
        if ts[a[0]] in rev and a[1]==1:
            assert ts[b[0]] in rev and b[1]==1
            u,v=A[a[0],0],A[b[0],0];E.append(((mp[u[0]],u[1]),(mp[v[0]],v[1])))
        elif ts[b[0]] in rev and b[1]==1:raise AssertionError('unpaired adapter side')
    return ts,ls,T,E


def legal(R,types,L):
    assert len({p for e in L for p in e})==2*len(L)
    assert all((types[b[0]],b[1]) in R[types[a[0]],a[1]] for a,b in L)


def test(C,rng,ct):
    R=table(C);D,cap,caps,ad,rev=transform(C,R);S=table(D)
    for p,bs in R.items():
        assert set(S[p])=={(ad[p,q],0) for q in bs}
        for q in bs:assert S[ad[p,q],0]==[p] and S[ad[p,q],1]==[(ad[q,p],1)]
    for i,ps in enumerate(caps):
        assert all(S[i,p]==[(cap,0)] for p in ps)
    E,idx,info,J=split(D);U=table(E)
    def constant_free(t):return iv(t) or ip(t) and all(map(constant_free,t[1:]))
    nonlinear=[(i,p,t) for i,c in enumerate(E) for p,(_,_,t) in enumerate(c) if len(vs(t))!=len(set(vs(t)))]
    assert len(nonlinear)==1 and len(E[nonlinear[0][0]])==1 and ht(nonlinear[0][2])==1
    assert all(len(c)<=3 and all(constant_free(t) for _,_,t in c) for c in E)
    for i,c in enumerate(E):assert max(Counter(v for _,_,t in c for v in vs(t)).values(),default=0)<=3
    ct['normal form checks']+=1
    types,L=sample(C,R,rng,rng.randrange(1,6));legal(R,types,L)
    ts,ls=full(C,types,L,cap,caps,ad);legal(S,ts,ls)
    us,ul=expand(D,ts,ls,idx);legal(U,us,ul)
    h,h1,h2=height(C,types,L),height(D,ts,ls),height(E,us,ul)
    assert (h is None)==(h1 is None)==(h2 is None)
    if h is not None:assert h<=h1<=h+1 and h1<=h2<=h1+J
    ct['full expansions']+=1;ct['full soluble' if h is not None else 'full insoluble']+=1
    # A deleted-edge submatching of a full gadget, and a fresh arbitrary split matching.
    for vs0,ls0 in [(us,[e for e in ul if rng.random()<.65]),sample(E,U,rng,rng.randrange(1,13))]:
        legal(U,vs0,ls0);a,b=collapse(D,E,info,vs0,ls0);legal(S,a,b)
        aa,bb,T,L0=complete(C,D,a,b,cap,caps,rev);legal(S,aa,bb);legal(R,T,L0)
        h=height(C,T,L0);hc=height(D,aa,bb);hp=height(D,a,b);hs=height(E,vs0,ls0)
        assert (h is None)==(hc is None);assert (hp is None)==(hs is None)
        if h is not None:assert h<=hc<=h+1 and hp is not None and hp<=hc and hs<=hp+J
        if hp is None:assert h is None
        ct['partial checks']+=1;ct['completed soluble' if h is not None else 'completed insoluble']+=1
        if h is None and hp is not None:ct['strict relaxations']+=1
        ct['attached base or cap instances']+=len(aa)-len(a)


def main():
    rng=random.Random(706);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.55 else rng.choice([V('x'),V('y'),V('z')])
    for _ in range(250):
        C=[[(rng.randrange(2),rng.randrange(2),term(2)) for _ in range(rng.randrange(1,5))] for _ in range(rng.randrange(1,5))];test(C,rng,ct)
    print(dict(ct),flush=True)
    # Constant elimination prepass, then reflection (small coded examples).
    def t(d):return P(t(d-1),t(d-1)) if d and rng.random()<.45 else rng.choice([V('x'),V('y'),'c','d'])
    ct2=Counter()
    for _ in range(20):
        C=[[(rng.randrange(2),rng.randrange(2),t(1)) for _ in range(rng.randrange(1,3))] for _ in range(rng.randrange(1,3))];D,K,_,_=codec(C);assert table(C)==table(D);test(D,rng,ct2)
    print('coded source checks:',dict(ct2),flush=True)
    # Occurs failure on self-link is restored only when all equality caps attached.
    x=V('x');C=[[('a',0,x),('a',1,P(x,x))]];R=table(C);D,cap,caps,ad,rev=transform(C,R)
    ts,ls=full(C,[0],[((0,0),(0,1))],cap,caps,ad)
    assert height(D,ts,ls) is None
    loose=[e for e in ls if ts[e[0][0]]!=cap and ts[e[1][0]]!=cap]
    assert height(D,ts,loose) is not None
    # Incompatible original linearized ports must not accidentally match via a wire.
    C=[[('a',0,P(x,P(x,V('y'))))],[('a',1,P(P(V('u'),V('v')),V('u')))]]
    R=table(C);assert not any(R.values());D,cap,caps,ad,rev=transform(C,R);assert not ad
    print('occurs restoration and incompatible-original-partner controls passed')
if __name__=='__main__':main()
