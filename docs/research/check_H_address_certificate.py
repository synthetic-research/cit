"""D33: bounded address connectivity and parity tree grammar.
Compare concrete instances with D31 quotient and universal tests with D23.
"""
from check_H_frames import V,P,iv,ip,ht,ren,quotient,build
from check_H_symbolic_boundary import symbolic,domain
from itertools import product,combinations
from collections import Counter,defaultdict
import random
PAIR=('pair',)

def local(c,d):
    W=[''.join(w) for k in range(d+1) for w in product('01',repeat=k)]
    T=len(W);ix={w:j for j,w in enumerate(W)}
    group={};labels={};classes={}
    def walk(p,t,w=''):
        if iv(t):
            for s in W:
                if len(w+s)<=d:group[p*T+ix[w+s]]=(t,s)
        else:
            labels[p*T+ix[w]]=PAIR if ip(t) else ('constant',t)
            if ip(t):walk(p,t[1],w+'0');walk(p,t[2],w+'1')
    for p,(_,_,t) in enumerate(c):walk(p,t)
    g=[]
    for j in range(len(c)*T):
        x=group.get(j,('singleton',j));g.append(classes.setdefault(x,len(classes)))
    masks=[]
    for p in range(len(c)):
        masks.append([sum([])]+[0]*((1<<T)-1) if T<=3 else None)
        # Do not enumerate boundary subsets for concrete tests at large depths.
        if masks[-1] is not None:
            for m in range(1,1<<T):
                b=m&-m; masks[-1][m]=masks[-1][m^b]^(1<<g[p*T+b.bit_length()-1])
    return W,g,labels,masks

def concrete(C,types,L,d,construct=False):
    if any(ht(t)>d for i in types for _,_,t in C[i]):return False,'syntax'
    if not types:return True,{}
    D=[local(C[k],d) for k in types];T=len(D[0][0]);off=[0]
    for i,k in enumerate(types):off.append(off[-1]+len(C[k])*T)
    par=list(range(off[-1]))
    def find(x):
        while par[x]!=x:par[x]=par[par[x]];x=par[x]
        return x
    def join(a,b):
        a,b=find(a),find(b)
        if a!=b:par[a]=b
    for i,(W,g,labels,masks) in enumerate(D):
        seen={}
        for j,k in enumerate(g):join(off[i]+j,seen.setdefault(k,off[i]+j))
    for (i,p),(j,q) in L:
        for w in range(T):join(off[i]+p*T+w,off[j]+q*T+w)
    lab={}
    for i,(W,g,labels,masks) in enumerate(D):
        for j,k in labels.items():
            r=find(off[i]+j)
            if r in lab and lab[r]!=k:return False,'clash'
            lab[r]=k
    W=D[0][0];ix={w:j for j,w in enumerate(W)}
    for i,k in enumerate(types):
        for p in range(len(C[k])):
            for j,w in enumerate(W):
                if len(w)==d and lab.get(find(off[i]+p*T+j))==PAIR:return False,'height'
    if not construct:return True,None
    out={}
    for i,k in enumerate(types):
        for p in range(len(C[k])):
            def term(w):
                l=lab.get(find(off[i]+p*T+ix[w]))
                if l==PAIR:return P(term(w+'0'),term(w+'1'))
                return 'nil' if l is None else l[1]
            out[i,p]=term('')
        # independently match all original ports with a common variable assignment
        env={}
        def match(a,b):
            if iv(a):return env.setdefault(a,b)==b
            if ip(a):return ip(b) and match(a[1],b[1]) and match(a[2],b[2])
            return a==b
        assert all(match(t,out[i,p]) for p,(_,_,t) in enumerate(C[k]))
    assert all(out[a]==out[b] for a,b in L)
    assert all(ht(t)<=d for t in out.values())
    return True,out

def oracle(C,types,L):
    t={(i,p):ren(a,i) for i,k in enumerate(types) for p,(_,_,a) in enumerate(C[k])}
    return quotient(t.values(),[(t[a],t[b]) for a,b in L])

def bad_tree(C,R,d):
    # Return a witness tree (type, reserved port, children) or None.
    for i,c in enumerate(C):
        if any(ht(t)>d for _,_,t in c):return (i,-1,()),0
    if not C:return None,0
    D=[local(c,d) for c in C];T=len(D[0][0]);M=(1<<T)-1
    # The universal grammar is exercised for d<=1 and explicit d=2 controls.
    mask_cache={}
    def pm(i,p,m):
        key=(i,p,m)
        if key not in mask_cache:
            g=D[i][1];z=0
            for j in range(T):
                if m>>j&1:z^=1<<g[p*T+j]
            mask_cache[key]=z
        return mask_cache[key]
    labels={l for W,g,B,m in D for l in B.values()}
    tests=[(a,b) for a,b in combinations(sorted(labels,key=repr),2)]
    if PAIR in labels:tests.append((PAIR,'depth'))
    maxstates=0
    for A,B in tests:
        ends=[]
        for i,c in enumerate(C):
            W,g,l,_=D[i];a=[v for v,z in l.items() if z==A];b=[v for v in range(len(g)) if len(W[v%T])==d] if B=='depth' else [v for v,z in l.items() if z==B]
            ends.append(([-1]+a,[-1]+b))
        S={} # (i,reserved,mask,s,t) -> concrete tree with corresponding marks forgotten
        while True:
            # Each transition only uses earlier productive states.
            options={a:{} for a in R}
            by_port=defaultdict(list)
            for (i,p,m,s,t),tree in S.items():by_port[i,p].append((m,s,t,tree))
            for a,bs in R.items():
                for b in bs:
                    for m,s,t,tree in by_port[b]:options[a].setdefault((m,s,t),tree)
            N={}
            for i,c in enumerate(C):
                g=D[i][1]
                # DP for all boundary records of this clause. Parity and counts
                # contributed by descendants and locally chosen endpoints.
                for p in range(-1,len(c)):
                    dp={}
                    for a,b in product(*ends[i]):
                        if a>=0 and a==b:continue
                        z=(1<<g[a] if a>=0 else 0)^(1<<g[b] if b>=0 else 0)
                        dp[z,int(a>=0),int(b>=0)]=()
                    for q in range(len(c)):
                        if q==p:continue
                        Q=dict(dp)
                        for (z,s,t),kids in dp.items():
                            for (m,u,v),child in options[i,q].items():
                                if s+u<=1 and t+v<=1:
                                    Q.setdefault((z^pm(i,q,m),s+u,t+v),kids+((q,child),))
                        dp=Q
                    if p<0:
                        if (0,1,1) in dp:return (i,-1,dp[0,1,1]),max(maxstates,len(S))
                    else:
                        for m in range(1,M+1):
                            for s,t in product(range(2),repeat=2):
                                key=(i,p,m,s,t);k=(pm(i,p,m),s,t)
                                if key not in S and k in dp:N[key]=(i,p,dp[k])
            if not N:break
            S.update(N);maxstates=max(maxstates,len(S))
    return None,maxstates

def expand(tree):
    types=[];L=[]
    def go(t):
        i,p,kids=t;k=len(types);types.append(i)
        for q,ch in kids:
            j=go(ch);L.append(((k,q),(j,ch[1])))
        return k
    go(tree);return types,L

def main():
    rng=random.Random(702);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.6 else rng.choice([V('x'),V('y'),V('z'),'c','d'])
    for _ in range(1200):
        C=[[(rng.randrange(2),rng.randrange(2),term(3)) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,5))]
        _,R,_=build(C);types=[rng.randrange(len(C)) for _ in range(rng.randrange(1,9))];A=[(i,p) for i,k in enumerate(types) for p in range(len(C[k]))];rng.shuffle(A);L=[]
        while A:
            a=A.pop();opts=[b for b in A if (types[b[0]],b[1]) in R[types[a[0]],a[1]]]
            if opts and rng.random()<.9:b=rng.choice(opts);A.remove(b);L.append((a,b))
        h=oracle(C,types,L);ct['oracle soluble' if h is not None else 'oracle insoluble']+=1
        for d in range(6):
            a,b=concrete(C,types,L,d,True);assert a==(h is not None and h<=d),(C,types,L,d,h,a,b)
            ct['concrete pass' if a else 'concrete '+b]+=1
    print('concrete:',dict(ct),flush=True)
    ut=Counter();peak=0
    for _ in range(400):
        C=[[(rng.randrange(2),rng.randrange(2),term(1)) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,4))];_,R,_=build(C)
        for d in (0,1):
            tree,n=bad_tree(C,R,d);peak=max(peak,n);a=tree is None;b=symbolic(C,R,d)[0];c=domain(C,R,d);assert a==b==c,(C,d,a,b,c)
            ut['positive' if a else 'negative']+=1
            if not a:
                types,L=expand(tree);h=oracle(C,types,L);assert h is None or h>d
                assert all((types[b[0]],b[1]) in R[types[a[0]],a[1]] for a,b in L)
                assert len({p for e in L for p in e})==2*len(L)
                ut['witnesses']+=1;ut['max witness nodes']=max(ut['max witness nodes'],len(types))
    print('universal:',dict(ut),'peak productive states',peak,flush=True)
    x,y,z=map(V,'xyz')
    # Unequal occurrence depths, consistent sharing: x occurs at root and at 0.
    C=[[('a',1,x),('b',1,P(x,y))],[('a',0,P(z,z))]];L=[((0,0),(1,0))]
    assert not concrete(C,[0,1],L,1)[0] and concrete(C,[0,1],L,2,True)[0]
    # D32 equality delay; arbitrary propagation time, constant minimum height.
    C=[[('a',1,P(z,z))],[('a',0,P(x,y)),('a',1,P(x,y))],[('a',0,P(z,z))]];_,R,_=build(C)
    assert bad_tree(C,R,1)[0] is None
    # Same-port-return clash after a linear relay, and overflow with no constants.
    C=[[('a',1,P(x,x))],[('a',0,P(y,'c')),('b',1,y)],[('b',0,'d')]];_,R,_=build(C)
    t,n=bad_tree(C,R,1);assert t is not None;assert oracle(C,*expand(t)) is None
    C=[[('a',0,x),('a',1,P(x,y))]];_,R,_=build(C)
    for d in (1,2):
        t,n=bad_tree(C,R,d);assert t is not None;h=oracle(C,*expand(t));assert h is None or h>d
    print('unequal-depth, delayed equality, nonlinear clash and occurs-growth controls passed',flush=True)
if __name__=='__main__':main()
