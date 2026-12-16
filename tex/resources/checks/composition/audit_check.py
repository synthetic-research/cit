from dataclasses import dataclass
from itertools import product
from random import Random
from collections import defaultdict, Counter
@dataclass(frozen=True)
class V: i:int

def vs(t):
    if isinstance(t,V): yield t
    elif isinstance(t,tuple):
        for x in t: yield from vs(x)
def subst(t,d):
    if isinstance(t,V): return d.get(t,t)
    if isinstance(t,tuple): return tuple(subst(x,d) for x in t)
    return t

def mgu(eqs):
    eqs=list(eqs); d={}
    while eqs:
        a,b=eqs.pop()
        if a==b: continue
        if isinstance(b,V) and not isinstance(a,V): a,b=b,a
        if isinstance(a,V):
            if a in set(vs(b)): return None
            s={a:b}; d={x:subst(t,s) for x,t in d.items()}; d[a]=b
            eqs=[(subst(x,s),subst(y,s)) for x,y in eqs]
        elif isinstance(a,tuple) and isinstance(b,tuple): eqs.extend(zip(a,b))
        else: return None
    return d

def canon(a,b):
    d={x:V(i) for i,x in enumerate(dict.fromkeys([*vs(a),*vs(b)]))}
    return subst(a,d),subst(b,d)

def fresh(f,start):
    d={x:V(start+i) for i,x in enumerate(dict.fromkeys(vs(f[0])))}
    return tuple(subst(t,d) for t in f)

def overlay(f,g):
    a,b=f;c,d=fresh(g,len(set(vs(a))))
    left={};right={}
    def merge(x,y):
        if isinstance(x,V): left[x]=y;return True
        if isinstance(y,V): right[y]=x;return True
        if isinstance(x,tuple) and isinstance(y,tuple):return all(merge(i,j) for i,j in zip(x,y))
        return x==y
    if not merge(b,c):return None
    return canon(subst(a,left),subst(d,right))

def joint(word):
    fs=[fresh(f,10*i) for i,f in enumerate(word)]
    eqs=[(x[1],y[0]) for x,y in zip(fs,fs[1:])]
    s=mgu(eqs)
    if s is None:return None,False
    p=canon(subst(fs[0][0],s),subst(fs[-1][1],s))
    return p,mgu(eqs+[(fs[-1][1],fs[0][0])]) is not None

def prefix(word):
    p=word[0]
    for g in word[1:]:
        p=overlay(p,g)
        if p is None:return None,False
    return p,mgu([(p[0],p[1])]) is not None

def shapes(h):
    atoms=['a','b','?']
    if not h:return atoms
    sub=shapes(h-1);return atoms+list(product(sub,repeat=2))
def pattern(t):
    n=0
    def rec(t):
        nonlocal n
        if t=='?':x=V(n);n+=1;return x
        if isinstance(t,tuple):return tuple(map(rec,t))
        return t
    return rec(t)
def depths(t,d=0):
    if isinstance(t,V):yield d
    elif isinstance(t,tuple):
        for x in t:yield from depths(x,d+1)
by=defaultdict(list)
for t in map(pattern,shapes(2)):by[tuple(sorted(depths(t)))].append(t)
from itertools import permutations
rng=Random(660)
flows=[]
for ds,ts in by.items():
    if len(ds)>3:continue
    for a in ts:
        for b in ts:
            av=list(vs(a));bv=list(vs(b));ad=list(depths(a));bd=list(depths(b))
            for p in permutations(range(len(av))):
                if all(bd[i]==ad[p[i]] for i in range(len(av))):
                    flows.append((a,subst(b,{bv[i]:av[p[i]] for i in range(len(av))})))
flows_by_input=defaultdict(list)
for f in flows:flows_by_input[f[0]].append(f)
counts=Counter()
for i in range(12000):
    n=1+i%7
    word=[rng.choice(flows)]
    for j in range(n-1):
        if i%2 and word[-1][1] in flows_by_input:word.append(rng.choice(flows_by_input[word[-1][1]]))
        else:word.append(rng.choice(flows))
    a=joint(word);b=prefix(word)
    assert a==b,(word,a,b)
    counts['words']+=1
    counts['open']+=a[0] is not None
    counts['closed']+=a[1]
# The shared-variable trap: independent endpoint freshening would falsely close.
f=((V(0),'a'),('b',V(0)))
assert not joint([f])[1]
assert mgu([(f[0],fresh(f,1)[1])]) is not None
print(len(flows),'balanced flow variants;',dict(counts),'all agree; shared-variable counterexample PASS')
