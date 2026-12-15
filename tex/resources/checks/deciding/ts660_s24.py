"""Study 24: test two-hole fork pruning, Python 3 stdlib."""
from random import Random
from dataclasses import dataclass
from functools import lru_cache

@dataclass(frozen=True)
class Var:
    name: int

X,Y=Var(0),Var(1)
FALLBACK='*'

def ispair(t): return isinstance(t,tuple)
@lru_cache(maxsize=100000)
def size(t): return 1+size(t[0])+size(t[1]) if ispair(t) else 1
@lru_cache(maxsize=100000)
def height(t): return 1+max(height(t[0]),height(t[1])) if ispair(t) else 0

def nodes(t,p=()):
    yield p,t
    if ispair(t):
        yield from nodes(t[0],p+(0,));yield from nodes(t[1],p+(1,))

def prefix(p,q):return q[:len(p)]==p

def disjoint(p,q):return not prefix(p,q) and not prefix(q,p)

def marks(t,M):
    forks=[p for p,s in nodes(t) if ispair(s) and size(s[0])>M and size(s[1])>M]
    protected={p for p in forks if any(disjoint(p,q) for q in forks)}
    maximal={p for p in protected if not any(q!=p and prefix(q,p) for q in protected)}
    return protected,maximal

def prune(t,cut,p=()):
    if p in cut:return FALLBACK
    if ispair(t):return prune(t[0],cut,p+(0,)),prune(t[1],cut,p+(1,))
    return t

def match(p,t,e):
    if isinstance(p,Var):
        if p in e:return e[p]==t
        e[p]=t;return True
    if ispair(p):return ispair(t) and match(p[0],t[0],e) and match(p[1],t[1],e)
    return p==t

def instantiate(p,e):
    if isinstance(p,Var):return e[p]
    if ispair(p):return tuple(instantiate(x,e) for x in p)
    return p

def holes(t):return {s:p for p,s in nodes(t) if isinstance(s,Var)}

def step(a,b,t):
    e={}
    assert match(a,t,e)
    return instantiate(b,e)

def random_ground(r,h,full=False):
    if h==0 or (not full and r.random()<.32):return r.choice('abc')
    return random_ground(r,h-1,full),random_ground(r,h-1,full)

def pattern(r,paths,p=()):
    if p in paths:return paths[p]
    if not any(prefix(p,q) for q in paths):return random_ground(r,r.randrange(3))
    return pattern(r,paths,p+(0,)),pattern(r,paths,p+(1,))

def random_rule(r):
    k=r.randrange(3)
    if not k:return random_ground(r,3),random_ground(r,3)
    depths=[r.randrange(1,5) for _ in range(k)]
    def paths():
        while True:
            ps=[tuple(r.randrange(2) for _ in range(d)) for d in depths]
            if k==1 or disjoint(*ps):return dict(zip(ps,(X,Y)))
    return pattern(r,paths()),pattern(r,paths())

def check_step(a,b,t,M):
    pa,pb=holes(a),holes(b)
    assert set(pa)==set(pb) and len(pa)<=2 and all(len(pa[x])==len(pb[x]) for x in pa)
    u=step(a,b,t)
    p,c=marks(t,M);q,d=marks(u,M)
    def transport(S):
        out=set()
        for s in S:
            vs=[v for v,z in pa.items() if prefix(z,s)]
            assert len(vs)==1,('exposed protected fork',a,b,s)
            v=vs[0];out.add(pb[v]+s[len(pa[v]):])
        return out
    assert transport(p)==q and transport(c)==d
    assert len(c)<=2 and len(d)<=2
    tt,uu=prune(t,c),prune(u,d)
    assert step(a,b,tt)==uu
    for s in (tt,uu):
        assert not marks(s,M)[0]
        assert size(s)<=(1+2*M)*(height(s)+1)**2+M
    return len(c),size(t),size(tt)

def main():
    r=Random(66024);n=protected=migration=0;largest=0;largest_pruned=0
    for i in range(2500):
        a,b=random_rule(r);M=max(size(a),size(b));p=holes(a)
        env={x:random_ground(r,r.randrange(9),full=(i%3==0)) for x in p}
        t=instantiate(a,env);u=step(a,b,t)
        # Each rule and its reverse form an actual closed run.
        for l,v,s in [(a,b,t),(b,a,u)]:
            count,before,after=check_step(l,v,s,M);n+=1;protected+=bool(count)
            migration+=bool(count) and holes(l)!=holes(v)
            if before>largest:largest=before;largest_pruned=after
    # A full tree: many protected nodes, but the maximal cut has two roots.
    a,b=(X,Y),(Y,X);M=3
    t=(random_ground(r,10,True),random_ground(r,10,True))
    count,before,after=check_step(a,b,t,M)
    assert count==2 and after==3
    print('random directed steps:',n,'with protected cuts:',protected,'with cuts and hole migration:',migration)
    print('largest random input:',largest,'nodes; pruned:',largest_pruned)
    print('full-tree fixture:',before,'nodes ->',after,'nodes; cut roots:',count)
    print('PASS: transport, canonical cut, rewrite commutation, size bound')
if __name__=='__main__':main()
