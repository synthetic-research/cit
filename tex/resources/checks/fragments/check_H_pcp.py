"""D7: compare PCP with direct unification of oriented path/cycle components."""
from itertools import product
from collections import Counter
import random

def pair(a,b): return ('p',a,b)
def var(*name): return ('v',*name)
def const(c): return ('c',c)
def context(bits,t,name):
    for j,b in reversed(list(enumerate(bits))):
        f=var(*name,j)
        t=pair(t,f) if b=='0' else pair(f,t)
    return t

def code(w):return ''.join('0'+b for b in w)
def tile(u,v,i):
    x,y=var(i,'x'),var(i,'y')
    return pair(context(code(u),x,(i,'u')),context(code(v),y,(i,'v'))),pair(x,y)
def start():
    z=var('start');return pair(z,z)
def end():return pair(context('1',const('c'),('end','c')),context('1',const('d'),('end','d')))

def unifies(eqs,rational=False):
    # Independent subterm graph closure; cycle check distinguishes finite and rational.
    nodes={}; children={}; labels={}; parent=[]
    def intern(t):
        if t in nodes:return nodes[t]
        i=len(parent);nodes[t]=i;parent.append(i)
        if t[0]=='p':children[i]=tuple(intern(u) for u in t[1:]);labels[i]=('p',)
        elif t[0]=='c':labels[i]=t
        return i
    todo=[(intern(a),intern(b)) for a,b in eqs]
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    while todo:
        a,b=map(root,todo.pop())
        if a==b:continue
        l,r=labels.get(a),labels.get(b)
        if l and r and l!=r:return False
        if a in children and b in children:todo.extend(zip(children[a],children[b]))
        parent[b]=a
        if not l and r:labels[a]=r
        if a not in children and b in children:children[a]=children[b]
    if rational:return True
    adj={root(i):tuple(map(root,children[i])) for i in children}
    active=set();done=set()
    def dfs(i):
        if i in active:return False
        if i in done:return True
        active.add(i)
        if not all(dfs(j) for j in adj.get(i,())):return False
        active.remove(i);done.add(i);return True
    return all(dfs(i) for i in adj)

def check(tiles,seq,counts):
    T=[tile(*tiles[j],i) for i,j in enumerate(seq)]
    base=[(a[1],b[0]) for a,b in zip(T,T[1:])]
    eq=''.join(tiles[j][0] for j in seq)==''.join(tiles[j][1] for j in seq)
    for s,e in product([False,True],repeat=2):
        L=base+([(start(),T[0][0])] if s else [])+([(T[-1][1],end())] if e else [])
        expected=not(s and e and eq)
        assert unifies(L)==expected and unifies(L,True)==expected,(tiles,seq,s,e)
        counts['path',expected]+=1
    L=base+[(T[-1][1],T[0][0])]
    assert not unifies(L) and unifies(L,True),(tiles,seq)
    counts['cycle',False]+=1

def main():
    assert not unifies([(start(),end())]) # not a partner
    words=['0','1','00','01','10','11']
    counts=Counter();rng=random.Random(677)
    for _ in range(200):
        tiles=[(rng.choice(words),rng.choice(words)) for _ in range(2)]
        for k in range(1,5):
            for seq in product(range(2),repeat=k):check(tiles,seq,counts)
    # Prefix-free terminator is necessary: differing raw words may be prefixes.
    check([('0','00')],(0,),counts)
    check([('0','01'),('10','0')],(0,1),counts) # equal concatenations 010
    print(sorted(counts.items()))
    print('Total component checks:',sum(counts.values()),'; no discrepancies')
if __name__=='__main__':main()
