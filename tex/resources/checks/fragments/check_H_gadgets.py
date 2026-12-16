"""D9: compare concrete matching unification before/after internal-component contraction."""
from collections import Counter
import random

def V(x): return isinstance(x,tuple) and x[0]=='v'
def P(x): return isinstance(x,tuple) and x[0]=='p'
def var(i,x): return ('v',i,x)
def pair(a,b): return ('p',a,b)
def rename(t,i):
    if isinstance(t,str): return var(i,t) if t.startswith('x') else t
    return pair(*(rename(a,i) for a in t[1:]))
def vars_(t):
    if V(t): return [t]
    if P(t): return vars_(t[1])+vars_(t[2])
    return []
def mgu(eqs):
    S={}
    def walk(t):
        while V(t) and t in S:t=S[t]
        return t
    def occurs(v,t):
        t=walk(t)
        return v==t or P(t) and any(occurs(v,x) for x in t[1:])
    todo=list(eqs)
    while todo:
        a,b=map(walk,todo.pop())
        if a==b:continue
        if not V(a) and V(b):a,b=b,a
        if V(a):
            if occurs(a,b):return None
            S[a]=b
        elif P(a) and P(b):todo.extend(zip(a[1:],b[1:]))
        else:return None
    def apply(t):
        t=walk(t)
        return pair(*(apply(x) for x in t[1:])) if P(t) else t
    return apply

def partner(a,b):
    return a[:2]==(b[0],1-b[1]) and mgu([(rename(a[2],0),rename(b[2],1))]) is not None

def contract(C,L,internal):
    """C concrete instance clauses; L disjoint links (i,p,j,q)."""
    T=[[rename(t,i) for _,_,t in c] for i,c in enumerate(C)]
    def eq(l):
        i,p,j,q=l;return T[i][p],T[j][q]
    original=mgu(map(eq,L)) is not None
    parents=list(range(len(C)))
    def root(i):
        while parents[i]!=i:i=parents[i]
        return i
    I=[l for l in L if C[l[0]][l[1]][0] in internal]
    E=[l for l in L if C[l[0]][l[1]][0] not in internal]
    for i,p,j,q in I:parents[root(i)]=root(j)
    groups={}
    for i in range(len(C)):groups.setdefault(root(i),[]).append(i)
    substitutions={}
    for g,ids in groups.items():
        f=mgu(eq(l) for l in I if root(l[0])==g)
        if f is None:
            assert not original
            return 'internal failure', False
        substitutions[g]=f
    A={(i,p):substitutions[root(i)](t) for i,c in enumerate(T) for p,t in enumerate(c) if C[i][p][0] not in internal}
    linear=all(len(vars_(t))==len(set(vars_(t))) for t in A.values())
    reduced=mgu((A[i,p],A[j,q]) for i,p,j,q in E) is not None
    assert original==reduced,(C,L,I,E)
    return ('linear boundary' if linear else 'nonlinear boundary'), original

def internal_dag(C,heads):
    ports=[(i,p) for i,c in enumerate(C) for p in range(len(c))]
    adj={a:[b for b in ports if C[a[0]][a[1]][0] in heads and partner(C[a[0]][a[1]],C[b[0]][b[1]])] for a in ports}
    # A step traverses an internal edge then exits via another port.
    follow={a:[(j,s) for j,q in adj[a] for s in range(len(C[j])) if s!=q and adj[j,s]] for a in ports}
    active=set();done=set()
    def visit(a):
        if a in active:return False
        if a in done:return True
        active.add(a)
        if not all(visit(b) for b in follow[a]):return False
        active.remove(a);done.add(a);return True
    return all(visit(a) for a in ports),adj

def variants(C,heads):
    from itertools import product
    from functools import lru_cache
    ok,adj=internal_dag(C,heads)
    if not ok:raise ValueError('unbounded internal graph')
    @lru_cache(None)
    def trees(i,reserved):
        choices=[]
        for p in range(len(C[i])):
            if p==reserved:continue
            opts=[None]
            for j,q in adj[i,p]:
                opts.extend((p,q,t) for t in trees(j,q))
            choices.append(opts)
        return [(i,tuple(x for x in a if x is not None)) for a in product(*choices)]
    out=[]
    for i in range(len(C)):
        for tr in trees(i,-1):
            types=[];L=[]
            def expand(t):
                v=len(types);types.append(t[0])
                for p,q,child in t[1]:L.append((v,p,expand(child),q))
                return v
            expand(tr)
            T=[[rename(t,k) for _,_,t in C[j]] for k,j in enumerate(types)]
            f=mgu((T[v][p],T[w][q]) for v,p,w,q in L)
            if f is None:return None
            boundary=[((j,p),f(T[k][p])) for k,j in enumerate(types) for p,(h,_,_) in enumerate(C[j]) if h not in heads]
            out.append(boundary)
    return out

def main():
    rng=random.Random(679);counts=Counter()
    def term(d):
        if d and rng.random()<.48:return pair(term(d-1),term(d-1))
        return rng.choice(['x','x2','x3','c','d'])
    for _ in range(3000):
        # a-ports are positive on core instances, negative on one-port leaves.
        # Hence all internal components are bounded stars, with at most 4 vertices.
        C=[]
        for i in range(rng.randrange(1,6)):
            C.append([(rng.choice(['a','b','c']),rng.randrange(2),term(2)) for _ in range(rng.randrange(1,4))])
            C[-1]=[(h,1 if h=='a' else s,t) for h,s,t in C[-1]]
        for i in range(rng.randrange(1,5)):C.append([('a',0,term(2))])
        ports=[(i,p) for i,c in enumerate(C) for p in range(len(c))];rng.shuffle(ports);L=[]
        while ports:
            i,p=ports.pop();candidates=[(j,q) for j,q in ports if partner(C[i][p],C[j][q])]
            if candidates and rng.random()<.9:
                j,q=rng.choice(candidates);ports.remove((j,q));L.append((i,p,j,q))
        counts[contract(C,L,{'a'})]+=1
    print('3000 concrete matchings, no discrepancies:', sorted(counts.items()))
    # Same-port-turn false positive: no single legal matching can use both partners.
    C=[[('a',1,pair('x','x'))],[('a',0,pair('c','x2'))],[('a',0,pair('x3','d'))]]
    assert partner(C[0][0],C[1][0]) and partner(C[0][0],C[2][0])
    assert contract(C,[(0,0,1,0)],{'a'})[1] and contract(C,[(0,0,2,0)],{'a'})[1]
    # Internal nonlinear leaf identifies two variables, both exposed args remain linear.
    C=[[('a',1,pair('x','x2')),('b',1,'x'),('c',1,'x2')],[('a',0,pair('x3','x3'))], [('b',0,'c')],[('c',0,'d')]]
    assert contract(C,[(0,0,1,0),(0,1,2,0),(0,2,3,0)],{'a'})==('linear boundary',False)
    print('Both explicit controls passed.')
    # A nonlinear leaf is eliminated; ambiguous b partners remain external.
    C=[[('a',1,pair('x','x2')),('b',1,'x'),('b',1,pair('x','c'))],
       [('a',0,pair('x3','x3'))],[('b',0,'x4')],[('b',0,pair('x5','x6'))]]
    G=variants(C,{'a'})
    assert G is not None and all(len(vars_(t))==len(set(vars_(t))) for g in G for _,t in g)
    print('Nonlinear programme: enumerated',len(G),'rooted gadget variants; all boundaries linear.')
    # Internal cycle cannot be contracted under the bounded-component test.
    assert not internal_dag([[('a',0,'x'),('a',1,'x')]],{'a'})[0]
    print('Internal self-cycle correctly rejected by bounded-component test.')
if __name__=='__main__':main()
