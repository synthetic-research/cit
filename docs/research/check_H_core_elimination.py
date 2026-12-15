"""D38: joint-boundary projection and finite two-port path saturation controls.
Uses D31's mgu and independent quotient. No universal general contact-grammar implementation.
"""
from check_H_frames import V,P,iv,ip,ht,vs,ren,canon,mgu,quotient,build,match
from collections import Counter,defaultdict
from itertools import product
import random


def canon_list(ts):
    M={}
    def f(t):
        if iv(t):return M.setdefault(t,V(len(M)))
        if ip(t):return P(f(t[1]),f(t[2]))
        return t
    return tuple(f(t) for t in ts)


def ground(t,S):
    if iv(t):return S.get(t,'nil')
    if ip(t):return P(ground(t[1],S),ground(t[2],S))
    return t


def canonical_pairs(C,R,core,d):
    # Exact path catalogue for the special two-port core. Ordered endpoints.
    S=set();todo=[]
    def put(a,b,t,u,n):
        t,u=canon_list((t,u));assert max(ht(t),ht(u))<=d
        key=(a,b,t,u)
        if key not in S:S.add(key);todo.append((key,n))
    for i in core:
        assert len(C[i])==2
        for p in (0,1):put((i,p),(i,1-p),C[i][p][2],C[i][1-p][2],1)
    for (a,b,t,u),n in todo:
        for j,q in R[b]:
            if j not in core:continue
            f=mgu([(ren(u,0),ren(C[j][q][2],1))]);assert f is not None
            put(a,(j,1-q),f(ren(t,0)),f(ren(C[j][1-q][2],1)),n+1)
    return S,max((n for _,n in todo),default=0)


def path_catalogue_test(rng,ct):
    # Pair-root linear core, hence H_1 by all-nil assignment. All one-port
    # terminals may be nonlinear or ground, of arbitrary random shallow shape.
    for _ in range(130):
        def pair(i):
            a,b=rng.sample(range(4),2);return P(V(a),V(b))
        C=[[(rng.randrange(2),s,pair(i)) for s in (0,1)] for i in range(rng.randint(1,3))]
        core=set(range(len(C)))
        def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.65 else rng.choice([V(0),V(1),'nil','c','d'])
        C += [[(rng.randrange(2),rng.randrange(2),term(2))] for _ in range(rng.randint(1,4))]
        _,R,_=build(C);S,nmax=canonical_pairs(C,R,core,1)
        ct['catalogues']+=1;ct['summary states']+=len(S);ct['max realization length']=max(ct['max realization length'],nmax)
        # Exhaustively enumerate all paths through the first two lengths
        # beyond maximum recorded shortest realization (capped at 5 for cost).
        # Independently compute joint MGU from actual chain, not composed summaries.
        D=set()
        def check(path):
            E=[];ts=[]
            for j,(i,p) in enumerate(path):
                a,b=[ren(C[i][q][2],j) for q in (p,1-p)];ts.append((a,b))
                if j:E.append((ts[j-1][1],a))
            f=mgu(E);assert f is not None
            t,u=canon_list((f(ts[0][0]),f(ts[-1][1])))
            a=(path[0][0],path[0][1]);b=(path[-1][0],1-path[-1][1]);key=(a,b,t,u)
            assert key in S;D.add(key);ct['direct path projections']+=1
            # Check all attached leaf choices, independently via full quotient.
            if len(path)<=2 or rng.random()<.08:
                for l,r in product([None]+[q for q in R[a] if q[0] not in core],[None]+[q for q in R[b] if q[0] not in core]):
                    E1=E[:];T1=[x for p in ts for x in p];E2=[];T2=[ren(t,0),ren(u,0)]
                    for k,(end,leaf) in enumerate(((0,l),(1,r))):
                        if leaf is None:continue
                        v=C[leaf[0]][leaf[1]][2];x=ren(v,len(path)+k);y=ren(v,k+1)
                        E1.append((ts[0][0] if end==0 else ts[-1][1],x));T1.append(x)
                        E2.append((T2[end],y));T2.append(y)
                    h=quotient(T1,E1);bnd=quotient(T2,E2)
                    assert (h is None)==(bnd is None)
                    if h is not None:assert bnd<=h<=bnd+1
                    ct['terminal comparisons']+=1;ct['terminal failures']+=h is None
            if len(path)>=min(5,nmax+2):return
            for i,p in R[b]:
                if i in core:check(path+[(i,p)])
        for i in core:
            for p in (0,1):check([(i,p)])
        if nmax<=5:assert D==S;ct['catalogue equality controls']+=1


def concrete_test(rng,ct):
    # Arbitrary concrete mixed matchings, including core cycles/branching.
    # Core roots all pair of variables (sharing across ports and nonlinear
    # arguments allowed), giving H_1 for the core by all-nil. Compare exact
    # projection against full independent congruence closure and reconstruct.
    for _ in range(700):
        def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.6 else rng.choice([V(0),V(1),'nil','c','d'])
        C=[[(rng.randrange(2),rng.randrange(2),P(V(rng.randrange(3)),V(rng.randrange(3)))) for p in range(rng.randint(1,3))] for i in range(rng.randint(1,3))]
        core=set(range(len(C)))
        C += [[(rng.randrange(2),rng.randrange(2),term(2)) for p in range(rng.randint(1,3))] for i in range(rng.randint(1,3))]
        _,R,_=build(C);types=[rng.randrange(len(C)) for i in range(rng.randint(1,10))]
        ports={(i,p):ren(t,i) for i,k in enumerate(types) for p,(_,_,t) in enumerate(C[k])}
        A=list(ports);rng.shuffle(A);links=[]
        while A:
            a=A.pop();opts=[b for b in A if (types[b[0]],b[1]) in R[types[a[0]],a[1]]]
            if opts and rng.random()<.9:b=rng.choice(opts);A.remove(b);links.append((a,b))
        E=[(ports[a],ports[b]) for a,b in links];h=quotient(ports.values(),E)
        vertices={i for i,k in enumerate(types) if k in core};adj=defaultdict(set)
        for a,b in links:
            if a[0] in vertices and b[0] in vertices:adj[a[0]].add(b[0]);adj[b[0]].add(a[0])
        groups=[];unseen=vertices.copy()
        while unseen:
            todo=[unseen.pop()];seen=set(todo)
            for i in todo:
                for j in adj[i]-seen:seen.add(j);unseen.remove(j);todo.append(j)
            groups.append(seen)
        owner={v:i for i,G in enumerate(groups) for v in G};new={a:t for a,t in ports.items() if a[0] not in vertices};Fs=[]
        outer=[]
        for a,b in links:
            if a[0] in vertices and b[0] in vertices:continue
            outer.append((a,b))
        for j,G in enumerate(groups):
            inside=[(ports[a],ports[b]) for a,b in links if a[0] in G and b[0] in G]
            f=mgu(inside);assert f is not None
            roots={a:f(t) for a,t in ports.items() if a[0] in G};assert all(ht(t)<=1 for t in roots.values())
            B=sorted({a for link in outer for a in link if a[0] in G})
            new.update({a:roots[a] for a in B});Fs.append((roots,B))
            ct['core components']+=1
            ct['cyclic core components']+=len(inside)>=len(G)
            ct['max contacts']=max(ct['max contacts'],len(B))
        D=[(new[a],new[b]) for a,b in outer];bnd=quotient(new.values(),D)
        assert (h is None)==(bnd is None);ct['concrete comparisons']+=1;ct['concrete failures']+=h is None
        if h is None:continue
        assert bnd<=h<=bnd+1
        # Explicitly reconstruct from nil-grounded compressed MGU.
        f=mgu(D);assert f is not None
        S={a:ground(f(t),{}) for a,t in new.items()};result={a:t for a,t in S.items() if a[0] not in vertices}
        for roots,B in Fs:
            env={}
            for a in B:
                mm=match(roots[a],S[a]);assert mm is not None
                for x,t in mm.items():assert env.setdefault(x,t)==t
            result.update({a:ground(t,env) for a,t in roots.items()})
        assert set(result)==set(ports) and all(result[a]==result[b] for a,b in links)
        for i,k in enumerate(types):
            env={}
            for p,(_,_,t) in enumerate(C[k]):
                mm=match(ports[i,p],result[i,p]);assert mm is not None
                for x,v in mm.items():assert env.setdefault(x,v)==v
        assert max(map(ht,result.values()),default=0)<=bnd+1;ct['reconstructed solutions']+=1


def main():
    rng=random.Random(719);ct=Counter();path_catalogue_test(rng,ct);concrete_test(rng,ct)
    # Swap wire with two nonlinear/ground end constraints: each separately
    # compatible with wire, but joint endpoint constraints clash.
    x,y,h=V('x'),V('y'),V('h')
    C=[[('a',0,P(x,y)),('a',1,P(y,x))],[('a',1,P(h,h))],[('a',0,P('c','d'))]]
    _,R,_=build(C);S,n=canonical_pairs(C,R,{0},1)
    t,u=next((t,u) for a,b,t,u in S if a==(0,0) and b==(0,1))
    assert mgu([(ren(t,0),ren(C[1][0][2],1)),(ren(u,0),ren(C[2][0][2],2))]) is None
    ct['nonlinear terminal clash control']+=1
    print(dict(ct))
if __name__=='__main__':main()
