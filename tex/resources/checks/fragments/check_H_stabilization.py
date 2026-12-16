"""D18: exact decomposition rounds for two-track relay programmes."""
from itertools import product
from collections import Counter
import random

def V(*a): return ('v', *a)
def P(a,b): return ('p',a,b)
def isv(t): return t[0]=='v'
def C(w,t,name):
    for j,b in reversed(list(enumerate(w))):
        s=V(name,j);t=P(t,s) if b=='0' else P(s,t)
    return t

def tile(u,v,i):
    x,y=V(i,'x'),V(i,'y');return P(x,y),P(C(u,x,(i,'u')),C(v,y,(i,'v')))

def unify(E):
    s={};E=list(E)
    def walk(t):
        while isv(t) and t in s:t=s[t]
        return t
    def occ(x,t):
        t=walk(t);return x==t or (not isv(t) and any(occ(x,z) for z in t[1:]))
    while E:
        a,b=map(walk,E.pop())
        if a==b:continue
        if isv(b) and not isv(a):a,b=b,a
        if isv(a):
            if occ(a,b):return False
            s[a]=b
        else:E.extend(zip(a[1:],b[1:]))
    return True

def rounds(T,E):
    ids={};ch={}
    def node(t):
        if t not in ids:
            i=len(ids);ids[t]=i
            if not isv(t):ch[i]=tuple(node(s) for s in t[1:])
        return ids[t]
    for t in T:node(t)
    links=[(node(a),node(b)) for a,b in E];n=len(ids)
    def cl(edges):
        p=list(range(n))
        def r(i):
            while p[i]!=i:i=p[i]
            return i
        for a,b in edges:p[r(a)]=r(b)
        # canonical partition labels
        z={};return tuple(z.setdefault(r(i),len(z)) for i in range(n))
    e=cl(links);k=0
    while True:
        f=cl(links+[(a,b) for i,x in ch.items() for j,y in ch.items() if e[i]==e[j] for a,b in zip(x,y)])
        if e==f:return k
        k+=1;e=f
        assert k<=n

def lcp(a,b):
    i=0
    while i<min(len(a),len(b)) and a[i]==b[i]:i+=1
    return i

def check(tiles,seq,ct):
    T=[tile(*tiles[i],j) for j,i in enumerate(seq)]
    allterms=[s for a in T for s in a];base=[(a[1],b[0]) for a,b in zip(T,T[1:])]
    U=''.join(tiles[i][0] for i in reversed(seq));W=''.join(tiles[i][1] for i in reversed(seq));r=lcp(U,W)
    h=V('F');f=P(h,h)
    # Complete path with F; every selected term included, including unmatched ports.
    e=base+[(T[-1][1],f)];k=rounds(allterms+[f],e)
    expected=r+1+int(r<min(len(U),len(W)))
    assert k==expected,(tiles,seq,U,W,k,expected)
    assert unify(e);ct['terminal path']+=1
    ct['max round']=max(ct['max round'],k)
    assert rounds(allterms,base)==(1 if len(seq)>1 else 0)
    assert unify(base);ct['open path']+=1
    cycle=base+[(T[-1][1],T[0][0])]
    assert rounds(allterms,cycle)==1
    assert not unify(cycle);ct['cycle']+=1

def main():
    rng=random.Random(687);ct=Counter();words=['0','1','00','01','10','11']
    for _ in range(200):
        tiles=[(rng.choice(words),rng.choice(words)) for _ in range(2)]
        for n in range(1,5):
            for seq in product(range(2),repeat=n):check(tiles,seq,ct)
    for tiles in [[('0','00')],[('0','1')],[('01','01')]]:
        for n in range(1,11):check(tiles,(0,)*n,ct)
    print(dict(ct))
if __name__=='__main__':main()
