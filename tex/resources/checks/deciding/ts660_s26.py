"""Study 26: one-hole monotone circuit value reduction (stdlib)."""
from dataclasses import dataclass
from itertools import product
from random import Random
from functools import lru_cache
@dataclass(frozen=True)
class V: pass
X=V(); PAD='pad'; NIL='nil'; BAD='bad'
def pad(k,t):
    for _ in range(k): t=(PAD,t)
    return t
def size(t): return 1+size(t[0])+size(t[1]) if isinstance(t,tuple) else 1
def holes(t,d=0):
    if t==X: return [d]
    if isinstance(t,tuple): return holes(t[0],d+1)+holes(t[1],d+1)
    return []
def match(p,t,e):
    if p==X: e[X]=t; return True
    if isinstance(p,tuple): return isinstance(t,tuple) and match(p[0],t[0],e) and match(p[1],t[1],e)
    return p==t
def sub(p,e):
    if p==X:return e[X]
    if isinstance(p,tuple):return tuple(sub(x,e) for x in p)
    return p
def value(c):
    vs=[]
    for op,*args in c:
        vs.append(op=='T' if op in ('T','F') else (all(vs[a] for a in args) if op=='A' else any(vs[a] for a in args)))
    return vs[-1]
def compile(c):
    m=len(c);rules={}
    def emit(j,k,a,b):
        u=(j,pad(m-j,a));v=(k,pad(m-k,b))
        assert holes(u)==holes(v) and len(holes(u))<=1 and size(u)==size(v)
        rules.setdefault(j,[]).append((u,v))
    emit(0,1,NIL,(m-1,NIL))
    for j in range(1,m+1):
        for g,(op,*args) in enumerate(c):
            if op=='T':emit(j,j-1,(g,X),X)
            if op=='O':
                for a in set(args):emit(j,j,(g,X),(a,X))
            if op=='A' and j<m:
                a,b=args;emit(j,j+1,(g,X),(a,(b,X)))
    return rules
def successors(t,rules):
    for a,b in rules.get(t[0],[]):
        e={}
        if match(a,t,e):yield sub(b,e)
def potential(t,m):
    j,s=t
    for _ in range(m-j):
        assert isinstance(s,tuple) and s[0]==PAD;s=s[1]
    total=0
    for _ in range(j):
        if not isinstance(s,tuple):break
        g,s=s
        if isinstance(g,int):total+=3**g
    return total
@lru_cache(None)
def tails(m,j):
    # Abstract unknown/malformed heads to BAD, and residual tail to NIL or BAD.
    if j==0:return (NIL,BAD)
    return (NIL,BAD)+tuple(product(tuple(range(m))+(BAD,),tails(m,j-1)))
def exhaustive(c):
    m=len(c);r=compile(c);states={(j,pad(m-j,s)) for j in range(m+1) for s in tails(m,j)}
    zero=(0,pad(m,NIL));seed=(1,pad(m-1,(m-1,NIL)))
    adj={t:set(successors(t,r)) for t in states};edges=0
    for t,ss in adj.items():
        for u in ss:
            assert u in states
            if t==zero:assert u==seed
            else:assert potential(u,m)<potential(t,m)
            edges+=1
    # Rank excludes all cycles except reset; independently check graph reachability.
    seen=set();todo=[seed]
    while todo:
        t=todo.pop()
        if t in seen:continue
        seen.add(t);todo.extend(adj[t]-seen)
    assert (zero in seen)==value(c)
    return len(states),edges,sum(map(len,r.values()))
def random_circuit(r,m):
    c=[]
    for i in range(m):
        op=r.choice(('T','F','A','O') if i else ('T','F'))
        c.append((op,) if op in ('T','F') else (op,r.randrange(i),r.randrange(i)))
    return c
def main():
    r=Random(66026);n=s=e=k=p=0
    for m in range(1,5):
        for _ in range(40):
            c=random_circuit(r,m);a,b,d=exhaustive(c);n+=1;s+=a;e+=b;k+=d;p+=value(c)
    print(f'{n} circuits; {s} quotient states; {e} edges; {k} rules; {p} true outputs; PASS')
    # Shared AND DAG forces exponential sequential proof expansion.
    for m in (2,5,10,15):
        c=[('T',)]+[('A',i-1,i-1) for i in range(1,m)];rules=compile(c)
        t=(1,pad(m-1,(m-1,NIL)));steps=0
        while t[0]!=0:
            out=list(successors(t,rules));assert len(out)==1;t=out[0];steps+=1
        assert steps==2**m-1
        print(f'shared AND DAG m={m}: {steps} expansion steps, {steps+1} cycle steps')
if __name__=='__main__':main()
