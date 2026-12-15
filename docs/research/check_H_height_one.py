"""D34: perfect-matching local grammar at d=0,1; compare D33."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'d33'))
from check_H_address_certificate import local,bad_tree,PAIR
from check_H_frames import V,P,ht,build
from collections import Counter,defaultdict
from itertools import combinations,product
import networkx as nx
import random

def feasible(g,T,ordinary,bits):
    # ordinary: list of (port, available endpoint-free masks)
    G=nx.Graph();classes=defaultdict(list)
    for q,ms in ordinary:
        for j in range(T):
            v=q*T+j;G.add_node(v);classes[g[v]].append(v)
        for m in ms:
            js=[q*T+j for j in range(T) if m>>j&1]
            assert len(js)==2;G.add_edge(*js)
    for k in range(max(g,default=-1)+1):
        vs=classes[k]
        if (len(vs)+(bits>>k&1))%2:vs.append(('dummy',k))
        G.add_nodes_from(vs);G.add_edges_from(combinations(vs,2))
    return 2*len(nx.max_weight_matching(G,maxcardinality=True))==len(G)

def decide(C,R,d):
    assert d<=1
    if any(ht(t)>d for c in C for _,_,t in c):return False
    D=[local(c,d) for c in C];T=2**(d+1)-1
    labels={x for _,_,l,_ in D for x in l.values()}
    cats=list(combinations(sorted(labels,key=repr),2))
    if PAIR in labels:cats.append((PAIR,'depth'))
    def parity(g,q,m):
        z=0
        for j in range(T):
            if m>>j&1:z^=1<<g[q*T+j]
        return z
    for A,B in cats:
        S=set()
        while True:
            avail=defaultdict(set)
            for i,p,m,s,t in S:avail[i,p].add((m,s,t))
            opts={q:set().union(*(avail[r] for r in ps)) for q,ps in R.items()}
            N=set()
            for i,c in enumerate(C):
                W,g,L,_=D[i];endsA=[-1]+[j for j,x in L.items() if x==A];endsB=[-1]+[j for j in range(len(g)) if (len(W[j%T])==d if B=='depth' else L.get(j)==B)]
                for p in range(-1,len(c)):
                    slots=[q for q in range(len(c)) if q!=p]
                    special=[(q,m,s,t) for q in slots for m,s,t in opts[i,q] if s or t]
                    base={q:{m for m,s,t in opts[i,q] if not(s or t)} for q in slots}
                    for k in range(3):
                        for spec in combinations(special,k):
                            used={q for q,m,s,t in spec}
                            if len(used)!=k:continue
                            s0=sum(s for q,m,s,t in spec);t0=sum(t for q,m,s,t in spec)
                            if max(s0,t0)>1:continue
                            z0=0
                            for q,m,s,t in spec:z0^=parity(g,q,m)
                            ordinary=[(q,base[q]) for q in slots if q not in used]
                            for a,b in product(endsA,endsB):
                                if a>=0 and a==b:continue
                                s=s0+(a>=0);t=t0+(b>=0)
                                if max(s,t)>1:continue
                                z=z0^(1<<g[a] if a>=0 else 0)^(1<<g[b] if b>=0 else 0)
                                if p<0:
                                    if s==t==1 and feasible(g,T,ordinary,z):return False
                                else:
                                    for m in range(1,1<<T):
                                        if m.bit_count()%2!=(s+t)%2:continue
                                        key=(i,p,m,s,t)
                                        if key not in S and key not in N and feasible(g,T,ordinary,z^parity(g,p,m)):N.add(key)
            if not N:break
            S|=N
    return True

def main():
    rng=random.Random(704);ct=Counter()
    # Local gadget independently compared to direct mask enumeration.
    for _ in range(500):
        T=rng.choice([1,3]);a=rng.randrange(1,7);k=rng.randrange(1,a*T+1);g=[rng.randrange(k) for _ in range(a*T)];bits=rng.randrange(1<<k)&((1<<(max(g)+1))-1)
        O=[(q,[m for m in range(1,1<<T) if m.bit_count()==2 and rng.random()<.5]) for q in range(a)]
        def p(q,m):
            z=0
            for j in range(T):
                if m>>j&1:z^=1<<g[q*T+j]
            return z
        from functools import reduce
        from operator import xor
        direct=any(reduce(xor,(p(q,m) for (q,_),m in zip(O,ms)),0)==bits for ms in product(*[[0]+l for q,l in O]))
        assert feasible(g,T,O,bits)==direct
        ct['local gadget comparisons']+=1
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.55 else rng.choice([V('x'),V('y'),'c','d'])
    for _ in range(40):
        C=[[(rng.randrange(2),rng.randrange(2),term(1)) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,4))];_,R,_=build(C)
        for d in (0,1):
            a=decide(C,R,d);b=bad_tree(C,R,d)[0] is None;assert a==b,(C,d,a,b)
            ct['universal comparisons']+=1;ct['positive' if a else 'negative']+=1
    print(dict(ct))
if __name__=='__main__':main()
