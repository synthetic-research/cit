"""D30 finite checks: linear incoming summaries, independent constraints, evaluation.
Uses D23's independent substitution and quotient solvers."""
from check_H_symbolic_boundary import V,P,iv,ip,vars,ht,ren,canon,mgu,quotient_height,table,symbolic
from collections import defaultdict,Counter
from itertools import product
import random

def nodes(t,w=''):
    yield w,t
    if ip(t):yield from nodes(t[1],w+'0');yield from nodes(t[2],w+'1')
def lin(t):
    xs=[x for _,x in nodes(t) if iv(x)];return len(xs)==len(set(xs))
def sub(t,s):return s[t] if iv(t) else P(sub(t[1],s),sub(t[2],s)) if ip(t) else t
def ground(t):return 'nil' if iv(t) else P(ground(t[1]),ground(t[2])) if ip(t) else t
def match(t,u):
    E={}
    def go(a,b):
        if iv(a):return E.setdefault(a,b)==b
        if ip(a):return ip(b) and go(a[1],b[1]) and go(a[2],b[2])
        return a==b
    return E if go(t,u) else None

def restrictions(c,children):
    # Match each arbitrary output to a LINEAR fresh summary. Independently
    # collect rigid labels forced on each original variable; no MGU used here.
    req=defaultdict(dict)
    def merge(x,Q):
        for w,t in nodes(Q):
            if iv(t):continue
            z=('pair',) if ip(t) else ('constant',t)
            if w in req[x] and req[x][w]!=z:return False
            req[x][w]=z
        return True
    def compare(a,b):
        if iv(b):return True
        if iv(a):return merge(a,b)
        if ip(a):return ip(b) and compare(a[1],b[1]) and compare(a[2],b[2])
        return a==b
    if not all(compare(c[q][2],Q) for q,Q in children):return None
    def build(x,w=''):
        z=req[x].get(w)
        if z is None:return V('free',x,w)
        if z[0]=='pair':return P(build(x,w+'0'),build(x,w+'1'))
        if any(s!=w and s.startswith(w) for s in req[x]):raise ValueError
        return z[1]
    try:return {x:build(x) for _,_,t in c for x in vars(t)}
    except ValueError:return None

def check(C,types,edges,ct):
    adj=defaultdict(list)
    for i,q,j in edges:adj[i].append((q,j))
    T={(i,p):ren(t,i) for i,k in enumerate(types) for p,(_,_,t) in enumerate(C[k])}
    E=[(T[i,q],T[j,0]) for i,q,j in edges]
    d=quotient_height(T.values(),E)
    Q={};R={};members={}
    def visit(i):
        members[i]={i};children=[];bad=False
        for q,j in adj[i]:
            a=visit(j);members[i]|=members[j]
            if not a:bad=True
            else:children.append((q,Q[j]))
        local=None if bad else restrictions(C[types[i]],children)
        S=members[i];e=[(T[u,q],T[v,0]) for u,q,v in edges if u in S and v in S]
        f=mgu(e);assert (local is None)==(f is None)
        ct['subtree solvability comparisons']+=1
        if local is None:return False
        R[i]=local;c=C[types[i]]
        # Compare the JOINT restriction on ALL original variables, not just input.
        xs=sorted(set().union(*(vars(t) for _,_,t in c)),key=repr)
        def tup(ys):return P(ys[0],tup(ys[1:])) if ys else 'nil'
        assert canon(tup([local[x] for x in xs]))==canon(tup([f(ren(x,i)) for x in xs]))
        ct['joint variable projections']+=1
        if c and c[0][1]==0:
            Q[i]=sub(c[0][2],local);assert lin(Q[i]) and canon(Q[i])==canon(f(T[i,0]))
            ct['linear summaries']+=1;ct['max summary height']=max(ct['max summary height'],ht(Q[i]))
        return True
    ok=visit(0);assert ok==(d is not None)
    ct['soluble' if ok else 'insoluble']+=1
    if not ok:return
    values={}
    def evaluate(i,inp=None):
        c=C[types[i]];s={x:ground(t) for x,t in R[i].items()}
        if inp is not None:
            z=match(c[0][2],inp);assert z is not None
            assert all(match(R[i][x],t) is not None for x,t in z.items());s.update(z)
        for p,(_,_,t) in enumerate(c):values[i,p]=sub(t,s)
        for q,j in adj[i]:assert match(Q[j],values[i,q]) is not None;evaluate(j,values[i,q])
    evaluate(0)
    assert all(values[i,q]==values[j,0] for i,q,j in edges)
    assert all(match(t,values[a]) is not None for a,t in T.items())
    h=max(map(ht,values.values()),default=0);assert h>=d
    ct['forward solutions']+=1;ct['max constructed height']=max(ct['max constructed height'],h)
    return h

def main():
    rng=random.Random(699);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.6 else rng.choice([V('x'),V('y'),V('z'),'c','d'])
    def linear(t):
        k=0
        def f(t):
            nonlocal k
            if iv(t):k+=1;return V(k)
            return P(f(t[1]),f(t[2])) if ip(t) else t
        # Preserve sharing with outputs where possible: replace repeated occurrences only.
        seen=set()
        def g(t):
            nonlocal k
            if iv(t):
                if t not in seen:seen.add(t);return t
                k+=1;return V('extra',k)
            return P(g(t[1]),g(t[2])) if ip(t) else t
        return g(t)
    for _ in range(800):
        C=[]
        for i in range(rng.randrange(1,5)):
            c=[] if rng.random()<.2 else [(rng.randrange(2),0,linear(term(2)))];c.extend((rng.randrange(2),1,term(2)) for _ in range(rng.randrange(1,4)));C.append(c)
        R=table(C);types=[rng.randrange(len(C))];edges=[];slots=[(0,q) for q,(_,s,t) in enumerate(C[types[0]]) if s==1 and R[types[0],q]]
        for i in range(1,rng.randrange(2,10)):
            if not slots:break
            a=rng.choice(slots);slots.remove(a);j,q=a;k,p=rng.choice(R[types[j],q]);assert p==0
            types.append(k);edges.append((j,q,i));slots.extend((i,s) for s,(_,sg,t) in enumerate(C[k]) if sg==1 and R[k,s])
        check(C,types,edges,ct)
    print('800 random oriented trees:',dict(ct))
    x,y,z=map(V,'xyz')
    C=[[('a',0,P(x,y)),('a',1,P(x,x)),('a',1,P(y,z))]]
    assert symbolic(C,table(C),1)[0] and not symbolic(C,table(C),0)[0]
    # Complete binary tree, copy, drop, fresh variable and branching.
    E=[(i,q,2*i+q) for i in range(15) for q in (1,2)];a=Counter();assert check(C,[0]*31,E,a)==1
    print('branching 31-node H_1 control:',dict(a))
    # Backward-only and forward-only growth. Self-links fail, but open paths soluble.
    for a,b in [(P(x,'c'),x),(x,P(x,'c'))]:
        C=[[('a',0,a),('a',1,b)]];E=[(i,1,i+1) for i in range(19)];k=Counter()
        assert check(C,[0]*20,E,k)==20
        assert quotient_height([a,b],[(a,b)]) is None
        print('20-node growth control:',dict(k))
    # No incoming root, multiple independently constrained outputs, shared x.
    C=[[('a',1,P(x,x)),('b',1,P(x,y))],[('a',0,P('c',z))],[('b',0,P(z,'d'))]]
    assert check(C,[0,1,2],[(0,0,1),(0,1,2)],Counter())==1
    print('root without incoming port control passed')
if __name__=='__main__':main()
