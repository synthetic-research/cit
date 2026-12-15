"""D40 finite controls: contraction/factorization, relative levels, signed grammar pumping.
Uses D31 quotient/mgu and D39 concrete DFS reconstruction. No MSO compiler.
"""
from check_H_frames import V,P,iv,ip,ht,vs,ren,mgu,quotient,match
from check_H_boundary_depth import dfs_eliminate,match_list
from collections import Counter,defaultdict
import random

def original(X,R):
    E=[(x,ren(t,('r',i))) for i,(S,T) in enumerate(R) for x,t in zip(S,T)]
    return quotient(list(X)+[t for e in E for t in e],E)

def contract(X,R):
    par={x:x for x in X}
    def root(x):
        while par[x]!=x:par[x]=par[par[x]];x=par[x]
        return x
    for S,T in R:
        first={}
        for x,t in zip(S,T):
            if t in first:par[root(x)]=root(first[t])
            else:first[t]=x
    D={x:root(x) for x in X};out=[]
    for S,T in R:
        first={};E=[]
        for x,t in zip(S,T):
            y=D[x]
            if y in first:E.append((first[y],t))
            else:first[y]=t
        f=mgu(E)
        if f is None:return D,None
        S=list(first);T=[f(first[x]) for x in S];occ=defaultdict(list)
        for i,t in enumerate(T):
            for v in set(vs(t)):occ[v].append(i)
        adj=[set() for _ in S]
        for I in occ.values():
            for i in I:adj[i].update(I)
        seen=set()
        for i in range(len(S)):
            if i in seen:continue
            Q=[i];seen.add(i)
            for j in Q:
                for k in adj[j]-seen:seen.add(k);Q.append(k)
            out.append((tuple(S[j] for j in Q),tuple(T[j] for j in Q)))
    return D,out

def levels(X,R):
    G=defaultdict(list);L=0
    def visit(t,x,d,occ):
        if iv(t):occ[t].append((x,d))
        if ip(t):visit(t[1],x,d+1,occ);visit(t[2],x,d+1,occ)
    for S,T in R:
        occ=defaultdict(list)
        for x,t in zip(S,T):visit(t,x,0,occ);L=max(L,ht(t))
        for Q in occ.values():
            x,a=Q[0]
            for y,b in Q[1:]:G[x].append((y,b-a));G[y].append((x,a-b))
    ell={};span=0
    for x in X:
        if x in ell:continue
        ell[x]=0;Q=[x]
        for v in Q:
            for w,d in G[v]:
                p=ell[v]+d
                if w in ell:
                    if ell[w]!=p:return None,L
                else:ell[w]=p;Q.append(w)
        lo=min(ell[v] for v in Q);hi=max(ell[v] for v in Q);span=max(span,hi-lo)
        for v in Q:ell[v]+=L-lo
    return span,L

def check(X,R,ct):
    h=original(X,R);D,S=contract(X,R);ct['contraction comparisons']+=1
    if S is None:
        assert h is None;ct['local contraction failures']+=1
    else:
        Y=list(dict.fromkeys(D.values()));h2=original(Y,S);assert h==h2
        ct['variables contracted']+=len(X)-len(Y)
        ct['factor scopes']+=len(S)
        s=dfs_eliminate(Y,S,Counter());assert (s is None)==(h is None)
        if s is not None:
            out={x:s[D[x]] for x in X};assert all(match_list(T,tuple(out[x] for x in A)) is not None for A,T in R)
            ct['reconstructions']+=1
    # Level test on original and on the factored system (when available).
    for Y,T in [(X,R)]+([] if S is None else [(list(dict.fromkeys(D.values())),S)]):
        k,l=levels(Y,T);ct['relative level comparisons']+=1
        if k is None:ct['inconsistent levels']+=1;continue
        ct['consistent levels']+=1
        if h is not None:assert h<=k+l;ct['height bounds checked']+=1

def random_relations(rng,ct):
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.55 else rng.choice([V(0),V(1),V(2),'nil','c','d'])
    for _ in range(800):
        X=[V('x',i) for i in range(rng.randint(1,10))];R=[]
        for j in range(rng.randint(0,13)):
            S=tuple(rng.sample(X,rng.randint(1,min(4,len(X)))))
            mode=rng.randrange(4)
            if mode==0:T=tuple(V(rng.randrange(2)) for x in S)
            elif mode==1:T=tuple(P(V(rng.randrange(3)),V(rng.randrange(3))) for x in S)
            else:T=tuple(term(2) for x in S)
            R.append((S,T))
        check(X,R,ct)

def controls(ct):
    for n in (1,5,20,100):
        X=[V('x',i) for i in range(n+1)];Y=[V('y',i) for i in range(n)];W=X+Y
        # Flat chain plus genuinely correlated nonflat caps: contraction star.
        R=[((x,y),(V(0),V(0))) for x,y in zip(X,X[1:])]+[((x,z),(P(V(0),V(0)),V(0))) for x,z in zip(X,Y)]
        D,S=contract(W,R);assert S is not None and len({D[x] for x in X})==1
        assert len(set(D.values()))==n+1 and original(W,R)==1
        check(W,R,ct);ct['contracted star controls']+=1
        # Nonflat correlated chain, no direct equalities, span one with caps.
        R=[((x,y),(P(V(0),V(1)),P(V(1),V(2)))) for x,y in zip(X,X[1:])]+[((x,z),(P(V(0),V(0)),V(0))) for x,z in zip(X,Y)]
        D,S=contract(W,R);assert S is not None and len(set(D.values()))==len(W)
        assert levels(W,R)==(1,1) and original(W,R)==1
        check(W,R,ct);ct['nonflat balanced-chain controls']+=1
        # Nonzero difference cycles need not be unification failures.
        R=[((x,y),(P(V(0),V(1)),P(V(2),P(V(0),V(3))))) for x,y in zip(X,X[1:]+X[:1])]
        assert levels(X,R)[0] is None and original(X,R)==2
        check(X,R,ct);ct['soluble nonzero-cycle controls']+=1
        # Actual constructor chains grow; closed chain has occurs failure.
        R=[((x,y),(P(V(0),'nil'),V(0))) for x,y in zip(X,X[1:])]
        assert levels(X,R)==(n,1) and original(X,R)==n
        check(X,R,ct)
        R.append(((X[-1],X[0]),(P(V(0),'nil'),V(0))))
        assert levels(X,R)[0] is None and original(X,R) is None
        check(X,R,ct);ct['growth/occurs controls']+=2

def signed_grammar(rng,ct):
    # Transition (head, child tuple, symbol weight); all states productive.
    # Trim by coaccessibility to accepting states. Compare bounded maxima
    # at later heights or explicitly extract a positive repeatable context.
    for _ in range(500):
        n=rng.randint(1,5);A=[i for i in range(n) if rng.randrange(2)] or [0]
        T=[(i,(),rng.randint(-5,5)) for i in range(n)]
        for i in range(n):
            for j in range(rng.randint(0,5)):
                T.append((i,tuple(rng.randrange(n) for _ in range(rng.randint(1,2))),rng.randint(-5,5)))
        U=set(A)
        while True:
            Z=U|{c for q,C,w in T if q in U for c in C}
            if Z==U:break
            U=Z
        T=[t for t in T if t[0] in U];s=len(U)
        vals={};trees={}
        def step(vals,trees):
            B={};D={}
            for q,C,w in T:
                if not all(c in vals for c in C):continue
                v=w+sum(vals[c] for c in C)
                if q not in B or B[q]<v:B[q]=v;D[q]=(q,w,tuple(trees[c] for c in C))
            return B,D
        for i in range(s):vals,trees=step(vals,trees)
        new,nt=step(vals,trees);assert set(vals)==set(new)==U
        if new==vals:
            for _ in range(8):new,nt=step(new,nt);assert new==vals
            ct['bounded signed grammars']+=1
            assert max(vals.values())<=5*sum(2**j for j in range(s+1))
        else:
            q=next(q for q in U if new[q]>vals[q]);t=nt[q]
            def weight(t):return t[1]+sum(map(weight,t[2]))
            def repeated(t,anc=(),path=()):
                for p,a in anc:
                    if a[0]==t[0]:return p,a,path,t
                for i,c in enumerate(t[2]):
                    r=repeated(c,anc+((path,t),),path+(i,))
                    if r:return r
            def replace(t,p,u):
                if not p:return u
                C=list(t[2]);C[p[0]]=replace(C[p[0]],p[1:],u);return t[0],t[1],tuple(C)
            while True:
                r=repeated(t);assert r is not None # else height<=s, contradiction
                p,a,pp,b=r;delta=weight(a)-weight(b)
                if delta>0:
                    # Repeat context once by replacing its hole subtree with a copy of itself.
                    rel=pp[len(p):];pump=replace(a,rel,a)
                    assert weight(pump)==weight(a)+delta
                    ct['positive pumping contexts']+=1;break
                t=replace(t,p,b);assert weight(t)>vals[q]
        ct['signed grammar comparisons']+=1

def main():
    rng=random.Random(721);ct=Counter();random_relations(rng,ct);controls(ct);signed_grammar(rng,ct);print(dict(ct))
if __name__=='__main__':main()
