"""D35: constant/head elimination and ternary clause splitting.
Independent finite matching quotient checks; no general H oracle."""
from check_H_frames import V,P,iv,ip,ht,vs,ren,match,mgu,quotient,build
from itertools import combinations,product,count
from collections import Counter
import random

def balanced(xs):
    if len(xs)==1:return xs[0]
    assert xs
    k=len(xs)//2
    return P(balanced(xs[:k]),balanced(xs[k:]))

def split(C):
    D=[];idx={};info=[];J=0
    for i,c in enumerate(C):
        xs=sorted(set(x for _,_,t in c for x in vs(t)),key=repr)
        w=balanced(xs or [V('dummy')]);J=max(J,ht(w))
        for p,lit in enumerate(c):
            idx[i,p]=len(D);info.append((i,p))
            e=[lit]
            if p:e.append((('internal',i,p-1),0,w))
            if p+1<len(c):e.append((('internal',i,p),1,w))
            D.append(e)
    return D,idx,info,J

def codec(C):
    labels={('pair',),('const','nil')}
    def cs(t):
        if ip(t):cs(t[1]);cs(t[2])
        elif not iv(t):labels.add(('const',t))
    for c in C:
        for h,s,t in c:labels.add(('head',h));cs(t)
    codes={a:i for i,a in enumerate(sorted(labels,key=repr))}
    b=max(1,(len(codes)-1).bit_length());ctr=count()
    def fresh():return V('aux',next(ctr))
    def tag(a):
        def bit(k):
            x,y=fresh(),fresh()
            return P(x,P(x,y)) if k==0 else P(P(x,y),x)
        return balanced([bit(int(z)) for z in format(codes[a],f'0{b}b')])
    def enc(t):
        if iv(t):return V('original',t)
        if ip(t):return P(tag(('pair',)),P(enc(t[1]),enc(t[2])))
        return P(tag(('const',t)),fresh())
    D=[[('one',s,P(tag(('head',h)),enc(t))) for h,s,t in c] for c in C]
    K=max(ht(tag(a)) for a in codes)
    frames={a:tag(a) for a in codes}
    def dec(t):
        if not ip(t):return 'nil'
        a,b=t[1:];kind=[k for k,f in frames.items() if k[0]!='head' and match(f,a) is not None]
        assert len(kind)<=1
        if not kind:return 'nil'
        k=kind[0]
        if k[0]=='const':return k[1]
        return P(dec(b[1]),dec(b[2])) if ip(b) else 'nil'
    return D,K,frames,dec

def data(C,types,L):
    T={(i,p):ren(t,i) for i,k in enumerate(types) for p,(_,_,t) in enumerate(C[k])}
    E=[(T[a],T[b]) for a,b in L];return T,E

def height(C,types,L):
    T,E=data(C,types,L);return quotient(T.values(),E)

def sample(C,R,rng,n):
    types=[rng.randrange(len(C)) for _ in range(n)];A=[(i,p) for i,k in enumerate(types) for p in range(len(C[k]))];rng.shuffle(A);L=[]
    while A:
        a=A.pop();opts=[b for b in A if (types[b[0]],b[1]) in R[types[a[0]],a[1]]]
        if opts and rng.random()<.85:b=rng.choice(opts);A.remove(b);L.append((a,b))
    return types,L

def expand(C,types,L,idx):
    ts=[];ls=[];mp={}
    for i,k in enumerate(types):
        for p in range(len(C[k])):
            j=len(ts);mp[i,p]=(j,0);ts.append(idx[k,p])
            if p:ls.append(((j-1,1 if p==1 else 2),(j,1)))
    ls.extend((mp[a],mp[b]) for a,b in L);return ts,ls

def collapse(C,D,info,types,L):
    par=list(range(len(types)))
    def root(i):
        while par[i]!=i:i=par[i]
        return i
    external=[]
    for a,b in L:
        if a[1]==0:
            assert b[1]==0;external.append((a,b))
        else:
            assert b[1]!=0;u,v=root(a[0]),root(b[0]);assert u!=v;par[u]=v
    M={};T=[];mp={};seen=set()
    for i,k in enumerate(types):
        j,p=info[k];r=root(i)
        if r not in M:M[r]=len(T);T.append(j)
        u=M[r];assert T[u]==j and (u,p) not in seen;seen.add((u,p));mp[i]=(u,p)
    return T,[(mp[a[0]],mp[b[0]]) for a,b in external]

def ground(t):return 'nil' if iv(t) else P(ground(t[1]),ground(t[2])) if ip(t) else t

def check_codec(C,D,K,dec,types,L,ct):
    h=height(C,types,L);h2=height(D,types,L);assert (h is None)==(h2 is None)
    if h is not None:
        assert h<=h2<=2*h+K+2,(h,h2,K)
        T,E=data(D,types,L);f=mgu(E);assert f is not None
        vals={a:dec(ground(f(t))[2]) for a,t in T.items()}
        O,_=data(C,types,L)
        for i in range(len(types)):
            assert mgu([(t,vals[a]) for a,t in O.items() if a[0]==i]) is not None
        assert all(vals[a]==vals[b] for a,b in L)
    ct['codec comparisons']+=1;ct['codec soluble' if h is not None else 'codec insoluble']+=1

def main():
    rng=random.Random(705);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.55 else rng.choice([V('x'),V('y'),V('z'),'c','d'])
    for _ in range(300):
        C=[[(rng.randrange(3),rng.randrange(2),term(2)) for _ in range(rng.randrange(1,6))] for _ in range(rng.randrange(1,5))]
        _,R,_=build(C);D,idx,info,J=split(C);_,S,_=build(D);E,K,frames,dec=codec(D);_,Q,_=build(E)
        assert S==Q;ct['encoded native tables']+=1
        assert max(map(len,E))<=3 and all(len(vs(t))>=1 for c in E for _,_,t in c)
        assert all(h=='one' for c in E for h,_,_ in c)
        def no_const(t):return iv(t) or ip(t) and no_const(t[1]) and no_const(t[2])
        assert all(no_const(t) for c in E for _,_,t in c)
        for a,b in combinations(frames.values(),2):
            assert quotient([ren(a,0),ren(b,1)],[(ren(a,0),ren(b,1))]) is None
            ct['disjoint tag pairs']+=1
        # expand original matching
        types,L=sample(C,R,rng,rng.randrange(1,7));ts,ls=expand(C,types,L,idx)
        h=height(C,types,L);h1=height(D,ts,ls);assert (h is None)==(h1 is None)
        if h is not None:assert h<=h1<=h+J
        assert all((ts[b[0]],b[1]) in S[ts[a[0]],a[1]] for a,b in ls)
        ct['expansion comparisons']+=1;ct['expanded soluble' if h is not None else 'expanded insoluble']+=1
        check_codec(D,E,K,dec,ts,ls,ct)
        # arbitrary partial gadget matching, including cross-copy reassembly
        ts,ls=sample(D,S,rng,rng.randrange(1,11));T,LL=collapse(C,D,info,ts,ls)
        assert all((T[b[0]],b[1]) in R[T[a[0]],a[1]] for a,b in LL)
        assert len({p for e in LL for p in e})==2*len(LL)
        h=height(C,T,LL);h1=height(D,ts,ls)
        # Partial chain may omit ports that carry additional syntax height, but
        # all constraint equations are retained; no equivalence of minima claimed.
        assert (h is None)==(h1 is None)
        if h is not None:assert h1<=h+J
        ct['partial collapse comparisons']+=1;ct['partial soluble' if h is not None else 'partial insoluble']+=1
        check_codec(D,E,K,dec,ts,ls,ct)
    # two incompatible constants forced via shared variable at distinct ports
    C=[[('a',1,V('x')),('b',1,V('x'))],[('a',0,'c')],[('b',0,'d')]]
    D,idx,info,J=split(C);E,K,frames,dec=codec(D);ts,ls=expand(C,[0,1,2],[((0,0),(1,0)),((0,1),(2,0))],idx)
    assert height(E,ts,ls) is None
    # Same constant across distinct heads: original no partner across heads.
    C=[[('a',1,'c')],[('b',0,'c')]];E,K,frames,dec=codec(C);assert all(not x for x in build(E)[1].values())
    print(dict(ct));print('clash-to-occurs and head separation controls passed')
if __name__=='__main__':main()
