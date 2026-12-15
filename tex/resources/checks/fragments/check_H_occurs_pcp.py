from itertools import product
from collections import Counter
import random

def V(*x):return ('v',*x)
def P(a,b):return ('p',a,b)
def C(bits,t,k):
    for j,b in reversed(list(enumerate(bits))):
        s=V(k,j);t=P(t,s) if b=='0' else P(s,t)
    return t

def enc(w):return ''.join('0'+c for c in w)
def relay(u,v,i):
    x,y=V(i,'x'),V(i,'y')
    return P(x,y),P(C(enc(u),x,(i,'u')),C(enc(v),y,(i,'v')))
def S():
    z=V('S','z');return P(C('1',P(z,z),'s0'),C('1',z,'s1'))
def F():
    x=V('F','x');return P(x,x)

def unify(eqs,rational=False):
    # Standard finite-term substitution with occurs check, independent of address comparison.
    if rational:
        # All terms here contain only pairs and variables; T=(T,T) is a solution.
        return True
    sub={}
    def walk(t):
        while t[0]=='v' and t in sub:t=sub[t]
        return t
    def occurs(x,t):
        t=walk(t);return x==t or (t[0]=='p' and (occurs(x,t[1]) or occurs(x,t[2])))
    E=list(eqs)
    while E:
        a,b=map(walk,E.pop())
        if a==b:continue
        if a[0]!='v' and b[0]=='v':a,b=b,a
        if a[0]=='v':
            if occurs(a,b):return False
            sub[a]=b
        else:
            assert a[0]==b[0]=='p'
            E.extend(zip(a[1:],b[1:]))
    return True

def compose(ops):
    # Partial prefix replacement r* -> s*.
    r=s=''
    for t,u in ops:
        if t.startswith(s):r+=t[len(s):];s=u
        elif s.startswith(t):s=u+s[len(t):]
        else:return None
    return r,s

def proper(a,b):return a!=b and (a.startswith(b) or b.startswith(a))

def check(tiles,seq,counts):
    T=[relay(*tiles[i],j) for j,i in enumerate(seq)]
    base=[(a[1],b[0]) for a,b in zip(T,T[1:])]
    U=''.join(tiles[i][0] for i in reversed(seq));W=''.join(tiles[i][1] for i in reversed(seq));eq=U==W
    for s,f in product([False,True],repeat=2):
        L=base+([(S(),T[0][0])] if s else [])+([(T[-1][1],F())] if f else [])
        actual=unify(L);want=not(s and f and eq)
        assert actual==want,(tiles,seq,s,f)
        counts['tree finite',actual]+=1
    # actual native address prefix maps: forward left, F turn, backward right, S turn
    ops=[('0','0'+enc(tiles[i][0])) for i in seq]+[('0','1')]+[('1'+enc(tiles[i][1]),'1') for i in reversed(seq)]+[('11','010')]
    p=compose(ops)
    assert (p is not None and proper(*p))==eq,(tiles,seq,p)
    counts['closed prefix growth',eq]+=1
    # Cycles alone are already finite-term unsolvable.
    assert not unify(base+[(T[-1][1],T[0][0])]);counts['relay cycle',False]+=1

def main():
    assert not unify([(S(),F())]);assert unify([(S(),relay('0','1',0)[0])]);assert unify([(relay('0','1',0)[1],F())])
    words=['0','1','00','01','10','11'];rng=random.Random(682);counts=Counter()
    for _ in range(200):
        tiles=[(rng.choice(words),rng.choice(words)) for _ in range(2)]
        for k in range(1,5):
            for seq in product(range(2),repeat=k):check(tiles,seq,counts)
    # Raw prefix difference in both directions; equal words with different tiles.
    for tiles,seq in [([('0','00')],(0,)),([('00','0')],(0,)),([('0','01'),('10','0')],(1,0))]:check(tiles,seq,counts)
    print(sorted(counts.items())); print('total',sum(counts.values()))
if __name__=='__main__':main()
