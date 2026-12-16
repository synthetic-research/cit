"""D15: exceptional intersections and constructive high-forest shortening."""
from itertools import product
from functools import lru_cache
from collections import Counter,defaultdict
import random
X='*'
def pair(t):return isinstance(t,tuple) and len(t)==2
def size(t):return 1+sum(map(size,t)) if pair(t) else 1
def height(t):return 1+max(map(height,t)) if pair(t) else 0
def subtrees(t):
    yield t
    if pair(t):
        for a in t:yield from subtrees(a)
def plug(p,t):return t if p==X else tuple(plug(s,t) for s in p) if pair(p) else p
@lru_cache(None)
def hasx(t):return X in set(subtrees(t))
def cut(t,r):
    if t==r:return X
    if not hasx(t):return t
    if not pair(t):return None
    a,b=(cut(s,r) for s in t)
    return None if a is None or b is None else (a,b)
@lru_cache(None)
def factors(t):
    assert hasx(t)
    if t==X:return ()
    for r in sorted({s for s in subtrees(t) if s!=X and hasx(s)},key=lambda s:(size(s),repr(s))):
        q=cut(t,r)
        if q is not None:return factors(q)+(r,)
    raise AssertionError(t)
def rebuild(w,t):
    for p in reversed(w):t=plug(p,t)
    return t
# Independent standard MGU, with variables encoded as triples.
def V(n):return ('v',n,0)
def isv(t):return isinstance(t,tuple) and len(t)==3

def mgu(eqs):
    S={}
    def walk(t):
        while isv(t) and t in S:t=S[t]
        return t
    def occ(x,t):
        t=walk(t);return x==t or pair(t) and any(occ(x,s) for s in t)
    todo=list(eqs)
    while todo:
        a,b=map(walk,todo.pop())
        if a==b:continue
        if isv(b) and not isv(a):a,b=b,a
        if isv(a):
            if occ(a,b):return None
            S[a]=b
        elif pair(a) and pair(b):todo.extend(zip(a,b))
        else:return None
    def apply(t):
        t=walk(t);return tuple(apply(s) for s in t) if pair(t) else t
    return apply

def match(p,t):
    vals=[]
    def go(a,b):
        if a==X:vals.append(b);return True
        if pair(a):return pair(b) and all(go(s,u) for s,u in zip(a,b))
        return a==b
    return vals[0] if go(p,t) and vals and all(v==vals[0] for v in vals) else None

def classify(p,q):
    x,y=V('x'),V('y');f=mgu([(plug(p,x),plug(q,y))])
    if f is None:return ('no',)
    a,b=f(x),f(y)
    def free(t):return any(isv(s) for s in subtrees(t))
    if free(a) or free(b):
        assert free(a) and free(b)
        assert isv(a) or isv(b)
        return ('free',)
    return ('fixed',a,b)

def forest(A,K,t):
    w=[]
    while size(t)>K:
        parents=[(a,match(a,t)) for a in A];parents=[(a,s) for a,s in parents if s is not None]
        assert len(parents)<=1,(t,parents,K)
        if not parents:break
        a,t=parents[0];w.append(a)
    return tuple(w),t

def main():
    rng=random.Random(684);ct=Counter()
    def tree(d,leaf):return (tree(d-1,leaf),tree(d-1,leaf)) if d and rng.random()<.62 else rng.choice(leaf)
    patterns={X}
    while len(patterns)<150:
        t=tree(3,[X,'c','d'])
        if hasx(t):patterns.add(t)
    patterns=sorted(patterns,key=repr)
    for t in patterns:
        f=factors(t);assert rebuild(f,X)==t
        for r in set(subtrees(t)):
            if hasx(r):
                q=cut(t,r)
                if q is not None:assert factors(q)+factors(r)==f
    for p,q in product(patterns,repeat=2):
        a,b=factors(p),factors(q);comp=a[:len(b)]==b or b[:len(a)]==a
        c=classify(p,q);assert (c[0]=='free')==comp,(p,q,c)
        if c[0]=='fixed':assert plug(p,c[1])==plug(q,c[2])
        ct[c[0]]+=1
    # Finite prime overlap region; all distinct prime intersections are empty or singleton.
    A=sorted(set(a for p in patterns for a in factors(p)),key=repr);K=1;over=0
    for i,a in enumerate(A):
        for b in A[i+1:]:
            c=classify(a,b);assert c[0]!='free'
            if c[0]=='fixed':K=max(K,size(plug(a,c[1])));over+=1
    # Generate values above/below the threshold using arbitrary patterns from A.
    # Validate unique high parents and word-root reconstruction on all suffixes.
    n=0
    for _ in range(1000):
        t=tree(2,['c','d','nil'])
        for k in range(rng.randrange(1,4)):
            a=rng.choice(A)
            if size(t)>300:break
            t=plug(a,t)
            w,r=forest(A,K,t);assert rebuild(w,r)==t;n+=1
            if size(t)>K:
                # Every high-child edge is uniquely described by its outer letter.
                assert w and w[0]==a
    # Explicit exceptional intersection, and unanchored shortening with common high suffix.
    p,q=(X,'c'),('c',X);assert classify(p,q)==('fixed','c','c')
    A0=[p,q,(X,X)];K0=3;base=('d',('c','d'))
    w,r=forest(A0,K0,base);assert not w and r==base
    # Build a connected family by prefix addition/removal above the base.
    words=[(),(p,),(q,p),((X,X),q,p),(q,p)]
    vals=[rebuild(w,base) for w in words]
    for w,t in zip(words,vals):assert forest(A0,K0,t)==(w,base)
    short=[rebuild(w,'nil') for w in words]
    assert short[1]==plug(p,short[0]) and short[2]==plug(q,short[1]) and short[3]==plug((X,X),short[2]) and short[3]==plug((X,X),short[4])
    print('patterns',len(patterns),'pair classifications',dict(ct),'primes',len(A),'distinct-prime overlaps',over,'K',K,'forest samples',n)
    print('exceptional intersection and common-base shortening controls passed')
if __name__=='__main__':main()
