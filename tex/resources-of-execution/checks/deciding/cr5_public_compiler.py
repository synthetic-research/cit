"""CR5 public-entry balanced wiring compiler; Python 3, no dependencies.
All navigation is compiled to indexed root rules, not a runtime oracle.
"""
from dataclasses import dataclass
from collections import defaultdict
from functools import lru_cache
from itertools import product
from fractions import Fraction

@dataclass(frozen=True)
class V:
    i: int
X,Y,Z=map(V,range(3))

def occ(t,d=0):
    if isinstance(t,V): yield t,d
    elif isinstance(t,tuple):
        for s in t: yield from occ(s,d+1)
def sz(t): return 1+sum(map(sz,t)) if isinstance(t,tuple) else 1
def pad(n,t):
    assert n>=0
    for _ in range(n): t=('pad',t)
    return t
@lru_cache(None)
def ballast(n):
    assert n>0 and n%2==1
    if n==1:return 'ballast'
    a=2*((n-3)//4)+1
    return ballast(a),ballast(n-1-a)
def subst(t,d):
    if isinstance(t,V):return d.get(t,t)
    if isinstance(t,tuple):return tuple(subst(s,d) for s in t)
    return t
def canon(a,b):
    d={x:V(i) for i,(x,_) in enumerate(occ(a))}
    return subst(a,d),subst(b,d)
def overlay(f,g):
    a,b=f; c,d=g
    ren={x:V(i+len(list(occ(a)))) for i,(x,_) in enumerate(occ(c))}
    c,d=subst(c,ren),subst(d,ren)
    l,r={},{}
    def merge(x,y):
        if isinstance(x,V): l[x]=y;return True
        if isinstance(y,V): r[y]=x;return True
        if isinstance(x,tuple) and isinstance(y,tuple):return all(merge(i,j) for i,j in zip(x,y))
        return x==y
    if merge(b,c):return canon(subst(a,l),subst(d,r))
def direct_joint(word):
    # Lazy Robinson unification: separate variable scopes, joint equations.
    fs=[]
    for i,r in enumerate(word):
        ren={x:V(4*i+j) for j,(x,_) in enumerate(occ(r.u))}
        fs.append((subst(r.u,ren),subst(r.v,ren)))
    env={}
    def walk(t):
        while isinstance(t,V) and t in env:t=env[t]
        return t
    def contains(x,t):
        t=walk(t)
        return x==t or isinstance(t,tuple) and any(contains(x,s) for s in t)
    eq=[(a[1],b[0]) for a,b in zip(fs,fs[1:])]
    while eq:
        a,b=map(walk,eq.pop())
        if a==b:continue
        if isinstance(b,V) and not isinstance(a,V):a,b=b,a
        if isinstance(a,V):
            if contains(a,b):return None
            env[a]=b
        elif isinstance(a,tuple) and isinstance(b,tuple):eq.extend(zip(a,b))
        else:return None
    def expand(t):
        t=walk(t)
        return tuple(map(expand,t)) if isinstance(t,tuple) else t
    return canon(expand(fs[0][0]),expand(fs[-1][1]))

def match(p,t):
    e={}
    def rec(p,t):
        if isinstance(p,V):
            if p in e:return e[p]==t
            e[p]=t;return True
        if isinstance(p,tuple) and isinstance(t,tuple):return all(rec(a,b) for a,b in zip(p,t))
        return p==t
    return e if rec(p,t) else None

@dataclass(frozen=True)
class Rule:
    a:str; b:str; u:object; v:object
class Program:
    def __init__(self,k):self.k=k;self.rules=[];self.by=defaultdict(list);self.serial=0
    def tag(self):self.serial+=1;return f'aux{self.serial}'
    def add(self,u,v,a='p',b='p'):
        l,r=list(occ(u)),list(occ(v))
        assert len(l)==len(r)==len(dict(l))==len(dict(r))<=self.k
        assert dict(l)==dict(r) and sz(u)==sz(v),(u,v)
        z=Rule(a,b,u,v);self.rules.append(z);self.by[a,u[0]].append(z)
    def boundary(self,u,v):
        self.add(u,u,'a','p');self.add(v,v,'p','b')
        self.add((u[0],X),(v[0],X),'a','b')
    def ground(self,t,limit=100000):
        port='a'; seen=set();n=0
        while port!='b':
            if (port,t) in seen:return 'loop',None,n
            seen.add((port,t));hits=[]
            for r in self.by.get((port,t[0]),[]):
                if port=='a' and r.b=='b':continue # specialized branch only
                e=match(r.u,t)
                if e is not None:hits.append((r.b,subst(r.v,e)))
            assert len(hits)<=1,('overlap',t)
            if not hits:return 'stop',None,n
            port,t=hits[0];n+=1
            if n>limit:raise RuntimeError('ground limit')
        return 'accept',t,n
    def residuals(self,limit=100000):
        # Explore ALL reachable canonical principal products, not prescribed words.
        todo=[(r.b,canon(r.u,r.v),(r,)) for r in self.rules if r.a=='a']; seen=set();out={}
        while todo:
            port,f,word=todo.pop()
            if port=='b':
                assert direct_joint(word)==f
                out[f]=len(word);continue
            key=port,f
            if key in seen:continue
            seen.add(key)
            if len(seen)>limit:raise RuntimeError('symbolic limit')
            for r in self.by.get((port,f[1][0]),[]):
                g=overlay(f,(r.u,r.v))
                if g is not None:todo.append((r.b,g,word+(r,)))
        return out,len(seen)
    def check_guards(self):
        n=0
        for (port,tag),rs in self.by.items():
            rs=[r for r in rs if not (r.a=='a' and r.b=='b')]
            for i,r in enumerate(rs):
                for s in rs[i+1:]:
                    assert overlay((r.u,r.u),(s.u,s.u)) is None, (port,tag,r,s)
                    n+=1
        return n
    def summary(self):return len(self.rules),sum(sz(r.u)+sz(r.v) for r in self.rules)

ZERO='zero'; BLANK='blank'
def head(s):return 'head:'+s
@dataclass
class Machine:
    alphabet:tuple; states:tuple; delta:dict; start:str='q'; accept:str='yes'; reject:str='no'
    def run(self,inp,L):
        a=list(inp)+[BLANK]*(L-len(inp));j=0;q=self.start;seen=set();steps=0
        while q not in (self.accept,self.reject):
            k=q,j,tuple(a)
            if k in seen:return 'loop',steps
            seen.add(k)
            if (q,a[j]) not in self.delta:return 'stop',steps
            q,b,d=self.delta[q,a[j]];a[j]=b;j+=d;steps+=1
            if not 0<=j<L:return 'stop',steps
        return ('accept' if q==self.accept else 'stop'),steps

class TreeCompiler(Program):
    def __init__(self,D):super().__init__(3);self.D=D
    def rec(self,q,i,f,c):
        D=self.D;return (q,(ballast(1+3*D*D-D-3*i*i+i),(pad(2*D+i,f),pad(2*D-2*i,c))))
    def same(self,s,t,i,f=X,c=Y,g=None,d=None):
        self.add(self.rec(s,i,f,c),self.rec(t,i,f if g is None else g,c if d is None else d))
    def nav(self,s,t,i,b,up=False):
        old=self.rec(s if not up else t,i,(X,Y),Z)
        new=self.rec(t if not up else s,i+1,X if b==0 else Y,('L' if b==0 else 'R',(Z,pad(3*i+1,Y if b==0 else X))))
        self.add(*( (new,old) if up else (old,new)))
    def descend(self,s,t,i,b):
        for j in range(i,self.D):
            n=t if j==self.D-1 else self.tag();self.nav(s,n,j,b);s=n
        if i==self.D:self.same(s,t,i)
    def ret(self,s,t):
        for i in range(self.D-1,-1,-1):
            n=t if i==0 else self.tag()
            for b in (0,1):self.nav(s,n,i,b,True)
            s=n
    def step(self,s,t,exit,dir=1):
        # Ascend maximal suffix (right for NEXT, left for PREV).
        # Turn once at opposite frame, then descend to extreme leaf.
        for i in range(self.D-1,-1,-1):
            asc=exit if i==0 else self.tag()
            if asc is not None:self.nav(s,asc,i,1 if dir==1 else 0,True)
            turn=self.tag();self.nav(s,turn,i,0 if dir==1 else 1,True)
            down=t if i==self.D-1 else self.tag();self.nav(turn,down,i,1 if dir==1 else 0)
            if i<self.D-1:self.descend(down,t,i+1,0 if dir==1 else 1)
            s=asc
    def dfs(self,s,t):
        e=[s]+[self.tag() for _ in range(self.D)];d=[t]+[self.tag() for _ in range(self.D)];turn=[self.tag() for _ in range(self.D)]
        for i in range(self.D):
            self.nav(e[i],e[i+1],i,0);self.nav(d[i+1],turn[i],i,0,True)
            self.nav(turn[i],e[i+1],i,1);self.nav(d[i+1],d[i],i,1,True)
        self.same(e[-1],d[-1],self.D)
    def compile(self,M,inp):
        D=self.D;assert 1<=len(inp)<=2**D
        self.boundary(self.rec('start',0,X,Y),self.rec('done',0,X,Y))
        # Require every incoming memory leaf ZERO. A prefix control writes input,
        # the rest writes blanks. The exact-full-prefix case has a root exit too.
        p=[self.tag() for _ in inp];rest=self.tag();self.descend('start',p[0],0,0)
        for j,s in enumerate(p):
            w=self.tag();self.same(s,w,D,ZERO,Y,head(inp[j]) if j==0 else inp[j])
            self.step(w,p[j+1] if j+1<len(p) else rest,'dispatch:'+M.start if j+1==len(p) else None)
        w=self.tag();self.same(rest,w,D,ZERO,Y,BLANK);self.step(w,rest,'dispatch:'+M.start)
        for q in M.states:
            if q==M.reject:continue
            if q==M.accept:self.same('dispatch:'+q,'cleanup',0);continue
            scan=self.tag();self.descend('dispatch:'+q,scan,0,0)
            skip=self.tag()
            for a in M.alphabet:self.same(scan,skip,D,a,Y,a)
            self.step(skip,scan,None)
            for a in M.alphabet:
                if (q,a) not in M.delta:continue
                q2,b,di=M.delta[q,a];w=self.tag()
                self.same(scan,w,D,head(a),Y,head(b) if di==0 else b)
                if di:
                    target=self.tag();self.step(w,target,None,di);w=self.tag()
                    for c in M.alphabet:self.same(target,w,D,c,Y,head(c))
                self.ret(w,'dispatch:'+q2)
        scan=self.tag();w=self.tag();self.descend('cleanup',scan,0,0)
        for a in M.alphabet:
            for c in (a,head(a)):self.same(scan,w,D,c,Y,ZERO)
        self.step(w,scan,'swap');self.same('swap','dfs',0,X,Y,Y,X)
        self.dfs('dfs','unswap');self.same('unswap','done',0,X,Y,Y,X)
        return self

class StackCompiler(Program):
    def __init__(self,L):super().__init__(2);self.L=L
    def rec(self,q,j,u,v):return (q+':'+str(j),(pad(self.L-j,u),pad(j,v)))
    def compile(self,M,inp):
        L=self.L;ini=list(inp)+[BLANK]*(L-len(inp));assert len(ini)==L
        def cons(a,t):
            for x in reversed(a):t=x,t
            return t
        u=self.rec('start',0,X,cons(ini,Y));v=self.rec('done',0,X,cons(ini,Y))
        self.boundary(u,v);self.add(u,self.rec(M.start,0,X,cons(ini,Y)))
        def same(s,t,j,a,b):self.add(self.rec(s,j,X,(a,Y)),self.rec(t,j,X,(b,Y)))
        def right(s,t,j,a,b):self.add(self.rec(s,j,X,(a,Y)),self.rec(t,j+1,(b,X),Y))
        def left(s,t,j,a):self.add(self.rec(s,j,(a,X),Y),self.rec(t,j-1,X,(a,Y)))
        for q in M.states:
            if q==M.reject:continue
            for j in range(L):
                if q==M.accept:self.add(self.rec(q,j,X,Y),self.rec('rewind',j,X,Y));continue
                for a in M.alphabet:
                    if (q,a) not in M.delta:continue
                    q2,b,d=M.delta[q,a]
                    if d==0:same(q,q2,j,a,b)
                    elif d==1 and j+1<L:right(q,q2,j,a,b)
                    elif d==-1 and j>0:
                        tag=self.tag();same(q,tag,j,a,b)
                        for c in M.alphabet:left(tag,q2,j,c)
        for j in range(1,L):
            for a in M.alphabet:left('rewind','rewind',j,a)
        self.add(self.rec('rewind',0,X,Y),self.rec('clear',0,X,Y))
        for j in range(L):
            for a in M.alphabet:right('clear','clear',j,a,ini[j])
        self.add(self.rec('clear',L,X,Y),self.rec('back',L,X,Y))
        for j in range(1,L+1):
            for a in M.alphabet:left('back','back',j,a)
        self.add(self.rec('back',0,X,Y),self.rec('done',0,X,Y))
        return self

def full(d,x):return x if d==0 else (full(d-1,x),full(d-1,x))
def tree(d,leaves):return next(leaves) if d==0 else (tree(d-1,leaves),tree(d-1,leaves))
def expected_tree(P):
    d=P.D;payload=tree(d,iter(V(i) for i in range(2**d)))
    return canon(P.rec('start',0,full(d,ZERO),payload),P.rec('done',0,full(d,ZERO),payload))

def fixtures():
    A=('0','1',BLANK)
    # Scan right, change 1 to 0, then move left to verify changed cell; reject 0.
    delta={('q','1'):('r','0',1),('q','0'):('no','0',0),('q',BLANK):('no',BLANK,0),
           ('r',BLANK):('l','1',-1),('r','0'):('l','1',-1),('r','1'):('l','0',-1),
           ('l','0'):('yes','1',0),('l','1'):('no','1',0),('l',BLANK):('no',BLANK,0)}
    yield Machine(A,('q','r','l','yes','no'),delta),('1',)
    yield Machine(A,('q','r','l','yes','no'),delta),('0',)
    # Move all the way to the right boundary, then return to first cell.
    delta={('q','1'):('r','0',1),('r','1'):('r','0',1),('r','0'):('l','1',-1),('l','0'):('yes','0',0)}
    yield Machine(A,('q','r','l','yes','no'),delta),('1','1','1','0')
    # Out-of-bounds and stationary transition fixtures.
    yield Machine(A,('q','yes','no'),{('q','1'):('yes','0',-1)}),('1',)
    yield Machine(A,('q','yes','no'),{('q','1'):('yes','0',0)}),('1',)

def main():
    total=0; malformed=0; guards=0
    for D in (1,2,3,4):
        for idx,(M,inp) in enumerate(fixtures()):
            if len(inp)>2**D:continue
            L=2**D;want,steps=M.run(inp,L)
            for P in (TreeCompiler(D).compile(M,inp),StackCompiler(L).compile(M,inp)):
                guards+=P.check_guards();out,n=P.residuals();broad=next(r for r in P.rules if r.a=='a' and r.b=='b');b=canon(broad.u,broad.v)
                assert b in out
                if isinstance(P,TreeCompiler):
                    f=expected_tree(P);start=P.rec('start',0,full(D,ZERO),full(D,'payload'));finish=P.rec('done',0,full(D,ZERO),full(D,'payload'))
                    bad=[P.rec('start',0,'bad',full(D,'payload')),P.rec('start',0,full(D,'wrong'),full(D,'payload')),P.rec('start',0,full(D,ZERO),'bad')]
                else:
                    entry=next(r for r in P.rules if r.a=='a' and r.b=='p');exit=next(r for r in P.rules if r.a=='p' and r.b=='b');f=canon(entry.u,exit.v);start=subst(f[0],{X:'left-tail',Y:'right-tail'});finish=subst(f[1],{X:'left-tail',Y:'right-tail'});bad=[]
                assert set(out)==({b,f} if want=='accept' else {b}),(D,idx,P.k,want,len(out))
                status,t,length=P.ground(start);assert status==want and (want!='accept' or t==finish),(D,idx,P.k,status,want)
                for x in bad:assert P.ground(x)[0]=='stop';malformed+=1
                if want=='accept':
                    e=match(b[0],f[0]);assert e is not None and subst(b[1],e)==f[1]
                    assert len(list(occ(f[0])))==(2**D if P.k==3 else 2)
                m,nodes=P.summary();rank=max(len(list(occ(t[0]))) for t in out);w=Fraction(1,2*m)
                print(f'D={D} case={idx} cap={P.k} {want} tm_steps={steps} rules={m} nodes={nodes} states={n} rank={rank} path={length} weight={w}')
                total+=1
    print('PASS',total,'compiler fixtures;',malformed,'malformed ground cases;',guards,'disjoint-guard comparisons; every accepted residual checked by direct joint unification')
    M,inp=next(fixtures())
    for D in (4,8,16,24,32):
        P=TreeCompiler(D).compile(M,inp)
        m,nodes=P.summary()
        print(f'compile only D={D} tape_capacity={2**D} rules={m} explicit_nodes={nodes}')
if __name__=='__main__':main()
