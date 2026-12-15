from itertools import product
from random import Random
L,R='L','R'; PAD='pad'; END='end'; BAD='bad'
def pad(n,t):
    for _ in range(n): t=(PAD,t)
    return t
def unpad(n,t):
    for _ in range(n):
        if not isinstance(t,tuple) or t[0]!=PAD:return None
        t=t[1]
    return t
def down(i,f,c,b):
    if not isinstance(f,tuple):return None
    return f[b],((L,R)[b],(c,pad(3*i+1,f[1-b])))
def up(i,f,c,b):
    if not isinstance(c,tuple) or c[0]!=(L,R)[b] or not isinstance(c[1],tuple):return None
    z,p=c[1];s=unpad(3*i+1,p)
    if s is None:return None
    return ((f,s) if b==0 else (s,f)),z
def rank(H,c):
    v=0
    for i in reversed(range(1,H)):
        if not isinstance(c,tuple) or c[0] not in (L,R) or not isinstance(c[1],tuple) or unpad(3*i+1,c[1][1]) is None:break
        v|=(c[0]==R)<<(H-1-i);c=c[1][0]
    return v
def advance(H,f,c,d,region,exit_ok=False):
    turn=0 if d==1 else 1
    for i in range(H-1,0,-1):
        z=up(i,f,c,1-turn)
        if z is not None:f,c=z;continue
        z=up(i,f,c,turn)
        if z is None:return None
        f,c=z
        for j in range(i,H):
            z=down(j,f,c,1-turn if j==i else turn)
            if z is None:return None
            f,c=z
        return 'leaf',f,c
    if exit_ok:
        z=up(0,f,c,region)
        if z is not None:return 'root',*z
    return None
def first(H,f,r):
    c=END
    for i in range(H):
        z=down(i,f,c,r if i==0 else 0)
        if z is None:return None
        f,c=z
    return f,c
def ascend(H,f,c,r):
    for i in reversed(range(H)):
        z=up(i,f,c,r) if i==0 else up(i,f,c,0) or up(i,f,c,1)
        if z is None:return None
        f,c=z
    return f if c==END else None
def digit_projection(t,h,K):
    if h==0:return [t if isinstance(t,int) and 0<=t<K else 0]
    if not isinstance(t,tuple):return [0]*(2**h)
    return digit_projection(t[0],h-1,K)+digit_projection(t[1],h-1,K)
def value(t,h,K):return sum(x*K**i for i,x in enumerate(digit_projection(t,h,K)))
def increment(H,root,K):
    z=first(H,root,1)
    if z is None:return None
    f,c=z
    for _ in range(2**(H-1)):
        if not isinstance(f,int) or not 0<=f<K:return None
        if f<K-1:return ascend(H,f+1,c,1)
        z=advance(H,0,c,1,1)
        if z is None:return None
        _,f,c=z
    return None
def scan(H,root,region,alphabet,prefix,rest):
    z=first(H,root,region)
    if z is None:return None
    f,c=z
    for j in range(2**(H-1)):
        if f not in alphabet:return None
        z=advance(H,prefix[j] if j<len(prefix) else rest,c,1,region,j>=len(prefix)-1)
        if z is None:return None
        kind,f,c=z
        if kind=='root':return f if c==END else None
    raise AssertionError('scan exceeded region')
def full(xs):
    if len(xs)==1:return xs[0]
    n=len(xs)//2;return full(xs[:n]),full(xs[n:])
def trees(h,atoms):
    if h==0:return list(atoms)
    a=trees(h-1,atoms);return list(atoms)+list(product(a,a))
# Exhaustive depth<=2 arbitrary clock trees, including wrong-depth leaves and illegal values.
checks=ok=0
for h in (1,2):
    for K in (2,3):
        for t in trees(h,(BAD,*range(K))):
            root=(BAD,t);z=increment(h+1,root,K);checks+=1
            if z is not None:
                ok+=1;assert z[0]==BAD and value(z[1],h,K)==value(t,h,K)+1
print('clock projection:',checks,'inputs;',ok,'successful strict increments')
# Exhaustive scans with malformed shape and extra descendants for h=1,2.
checks=ok=0
for h in (1,2):
    for t in trees(h+1,(BAD,0,1)):
        for p in ([],[1],[1,0],[1]*2**h):
            z=scan(h+1,(t,BAD),0,(0,1),p,0);checks+=1
            if z is not None:
                ok+=1;assert z==(full(p+[0]*(2**h-len(p))),BAD)
print('reset scan:',checks,'inputs;',ok,'canonical exits')
# Random malformed contexts, arbitrary focus trees, both navigation directions.
rng=Random(660301);checks=ok=0
for H in range(2,8):
    for _ in range(5000):
        c=rng.choice((END,BAD));f=full([0]*2**rng.randrange(0,4))
        for i in range(H):
            s=full([0]*2**rng.randrange(0,4));b=rng.choice((L,R,BAD));n=rng.choice((3*i+1,3*i+1,3*i+1,3*i,3*i+2));c=(b,(c,pad(n,s)))
        for d in (-1,1):
            z=advance(H,f,c,d,0);checks+=1
            if z is not None:
                ok+=1;assert rank(H,z[2])==rank(H,c)+d
print('malformed navigation:',checks,'inputs;',ok,'exact rank changes; PASS')
