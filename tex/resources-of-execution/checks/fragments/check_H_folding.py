"""D11: exact deterministic port folding versus exhaustive partitions.
Also checks the nonlinear projection-width and failed-pump controls.
"""
from collections import Counter
from itertools import combinations
import random


def valid_quotient(types, edges, classes, close=False):
    """Independent check of a proposed partition. A port has at most one target."""
    if close and classes[0] != classes[-1]: return False
    ct = {}
    for t,c in zip(types,classes):
        if c in ct and ct[c] != t: return False
        ct[c]=t
    incidence={}
    for v,p,w,q in edges:
        a,b=(classes[v],p),(classes[w],q)
        if a==b:return False
        for x,y in [(a,b),(b,a)]:
            if x in incidence and incidence[x]!=y:return False
            incidence[x]=y
    return True


def fold(types, edges, close=False):
    parents=list(range(len(types)))
    def root(v):
        while parents[v]!=v:
            parents[v]=parents[parents[v]];v=parents[v]
        return v
    def join(v,w):
        v,w=root(v),root(w)
        if types[v]!=types[w]:return False
        parents[v]=w
        return True
    if close and not join(0,len(types)-1):return None
    while True:
        targets={}; changed=False
        for v,p,w,q in edges:
            for v0,p0,w0,q0 in [(v,p,w,q),(w,q,v,p)]:
                a,b=(root(v0),p0),(root(w0),q0)
                if a==b:return None
                if a in targets:
                    z,r=targets[a]
                    if r!=q0 or types[root(z)]!=types[b[0]]:return None
                    if root(z)!=b[0]:
                        if not join(z,b[0]):return None
                        changed=True
                        break
                else: targets[a]=b
            if changed:break
        if not changed:
            classes=tuple(root(v) for v in range(len(types)))
            assert valid_quotient(types,edges,classes,close)
            return classes


def exhaustive(types,edges,close):
    """Enumerate every set partition, independently of folding."""
    n=len(types)
    def go(a):
        if len(a)==n:return valid_quotient(types,edges,a,close)
        for k in range(1+max(a)+1):
            if k in a and types[a.index(k)]!=types[len(a)]:continue
            if go(a+[k]):return True
        return False
    return go([0])


def randomized():
    rng=random.Random(680);counts=Counter()
    # Each type has 2 positive ports (0,1), 2 negative ports (2,3).
    # All oppositely signed ports partner, e.g. variable arguments of one head.
    for _ in range(1500):
        n=rng.randrange(1,8);types=[rng.randrange(3) for _ in range(n)]
        edges=[]
        for i in range(n-1):
            p=rng.randrange(4);q=rng.choice([2,3] if p<2 else [0,1])
            edges.append((i,p,i+1,q))
        for close in [False,True]:
            a=fold(types,edges,close) is not None
            b=exhaustive(types,edges,close)
            assert a==b,(types,edges,close,a,b)
            counts[close,a]+=1
    print('Folding vs exhaustive partitions:',sorted(counts.items()))


def unify(eqs):
    # variables are ('v',name); pairs ('p',left,right); constants are strings.
    S={}
    def isv(t):return isinstance(t,tuple) and t[0]=='v'
    def isp(t):return isinstance(t,tuple) and t[0]=='p'
    def walk(t):
        while isv(t) and t in S:t=S[t]
        return t
    def occ(x,t):
        t=walk(t)
        return t==x or isp(t) and any(occ(x,u) for u in t[1:])
    todo=list(eqs)
    while todo:
        a,b=map(walk,todo.pop())
        if a==b:continue
        if isv(b) and not isv(a):a,b=b,a
        if isv(a):
            if occ(a,b):return False
            S[a]=b
        elif isp(a) and isp(b):todo.extend(zip(a[1:],b[1:]))
        else:return False
    return True


def controls():
    V=lambda x:('v',x);P=lambda x,y:('p',x,y)
    # C=[a+((x,x))]; D=[a-(y),a-((y,y))].
    # Two distinct copies of C can use distinct ports of D.
    x,z,y=map(V,['x','z','y'])
    assert unify([(P(x,x),y),(P(z,z),P(y,y))])
    assert not unify([(P(x,x),y),(P(x,x),P(y,y))])
    # Last same-port sharing in C maps address 0 to 1. Folding the two
    # C endpoints is prohibited: one C port would have two D partner ports.
    types=['C','D','C'];edges=[(0,0,1,0),(1,1,2,0)]
    assert fold(types,edges) is not None
    assert fold(types,edges,True) is None
    # Long homogeneous relay: any fixed radius can miss the conflict in folding.
    for radius in range(1,11):
        m=2*radius+4
        types=['S']+['C']*m+['F'];edges=[(i,1 if i else 0,i+1,0) for i in range(m+1)]
        # Re-index a trace to put adjacent middle C copies at its two endpoints,
        # while retaining the whole original matching's used links.
        a=radius+1;b=a+1
        order=[a]+[i for i in range(len(types)) if i not in (a,b)]+[b]
        pos={v:i for i,v in enumerate(order)}
        T=[types[i] for i in order];E=[(pos[v],p,pos[w],q) for v,p,w,q in edges]
        assert fold(T,E) is not None and fold(T,E,True) is None
    print('Failed-growth-loop and 10 relay-neighborhood controls passed.')
    # Internal chain of length m: MGU exposes (z_{i-1},z_i); z_0=c,z_m=d.
    # A nonlinear leaf (w_i,w_i) identifies its two ends. All m needed.
    checks=0
    for m in range(2,11):
        zz=[V(('z',i)) for i in range(m+1)];base=[(zz[0],'c'),(zz[-1],'d')]
        for mask in range(1<<m):
            eqs=base+[(P(zz[i],zz[i+1]),P(V(('w',i)),V(('w',i)))) for i in range(m) if mask>>i&1]
            assert unify(eqs)==(mask!=(1<<m)-1),(m,mask)
            checks+=1
    print('Projection-width controls:',checks,'subsets of exposed constraints; only full sets fail.')


if __name__=='__main__':
    randomized();controls()
