"""Study 25: explicit three-variable balanced zipper compiler and finite tests.
Python 3 standard library. No context-rewriting oracle.
"""
from dataclasses import dataclass
from itertools import product
from random import Random
from functools import lru_cache
@dataclass(frozen=True)
class V:
    name: str
X,Y,Z=map(V,'XYZ')
PAD='pad'; END='end'; BAD='?'; L='left'; R='right'
A=('0','1','B')
def pad(n,t):
    assert n>=0
    for _ in range(n):t=(PAD,t)
    return t
@lru_cache(None)
def ballast(n):
    # Any odd node count, with logarithmic height.
    assert n>=1 and n%2
    if n==1:return 'ballast'
    a=2*((n-3)//4)+1
    return ballast(a),ballast(n-1-a)
def size(t):return 1+sum(map(size,t)) if isinstance(t,tuple) else 1
def vars_at(t,d=0):
    if isinstance(t,V):yield t,d
    elif isinstance(t,tuple):
        yield from vars_at(t[0],d+1);yield from vars_at(t[1],d+1)
def match(p,t,e):
    if isinstance(p,V):
        if p in e:return e[p]==t
        e[p]=t;return True
    if isinstance(p,tuple):return isinstance(t,tuple) and len(t)==2 and match(p[0],t[0],e) and match(p[1],t[1],e)
    return p==t
def inst(p,e):
    if isinstance(p,V):return e[p]
    if isinstance(p,tuple):return tuple(inst(x,e) for x in p)
    return p
def tree(xs):
    if len(xs)==1:return xs[0]
    k=len(xs)//2;return tree(xs[:k]),tree(xs[k:])
def unpad(n,t):
    for _ in range(n):
        if not isinstance(t,tuple) or t[0]!=PAD:return None
        t=t[1]
    return t
class Compiler:
    def __init__(self,H):
        self.H=H;self.rules={};self.depth={};self.serial=0
    def tag(self,i):
        self.serial+=1;s='phase'+str(self.serial);self.depth[s]=i;return s
    def state(self,s,f,c):
        H=self.H;i=self.depth[s];b=1+3*H*H-H-(3*i*i-i)
        return s,(ballast(b),(pad(2*H+i,f),pad(2*H-2*i,c)))
    def emit(self,s,t,f,c,g,d):
        a,b=self.state(s,f,c),self.state(t,g,d)
        u,v=list(vars_at(a)),list(vars_at(b))
        assert len(u)<=3 and len(u)==len(set(x for x,_ in u)) and len(v)==len(set(x for x,_ in v)) and dict(u)==dict(v)
        assert size(a)==size(b)
        self.rules.setdefault(s,[]).append((a,b))
    def go(self,s,t,root=False):
        assert self.depth[s]==self.depth[t]
        self.emit(s,t,X,END if root else Y,X,END if root else Y)
    def split_parts(self,i,b):
        return ((X,Y),Z,(X if b==0 else Y),(L if b==0 else R,(Z,pad(3*i+1,Y if b==0 else X))))
    def down(self,s,t,b):
        i=self.depth[s];assert self.depth[t]==i+1
        self.emit(s,t,*self.split_parts(i,b))
    def up(self,s,t,b):
        i=self.depth[t];assert self.depth[s]==i+1
        a,c,f,d=self.split_parts(i,b);self.emit(s,t,f,d,a,c)
    def write(self,s,t,a,b):
        assert self.depth[s]==self.depth[t]==self.H
        self.emit(s,t,a,Y,b,Y)
    def descend(self,s,leaf,b):
        for i in range(self.depth[s],self.H):
            t=leaf if i+1==self.H else self.tag(i+1)
            self.down(s,t,b);s=t
        assert s==leaf
    def first(self,s,leaf,region):
        a,b=self.tag(0),self.tag(1);self.go(s,a,root=True);self.down(a,b,region)
        self.descend(b,leaf,0)
    def advance(self,s,leaf,end,region,direction=1):
        # From a leaf, search for a turn, then descend to nearest leaf.
        assert self.depth[s]==self.depth[leaf]==self.H
        turn=0 if direction==1 else 1
        for i in range(self.H,1,-1):
            cont,t=self.tag(i-1),self.tag(i-1)
            self.up(s,cont,1-turn);self.up(s,t,turn)
            # Turn and descend; at parent depth i-1, the first new bit is opposite.
            if i==self.H:self.down(t,leaf,1-turn)
            else:
                z=self.tag(i);self.down(t,z,1-turn);self.descend(z,leaf,turn)
            s=cont
        if end is not None:self.up(s,end,region)
    def ascend(self,s,end,region):
        for i in range(self.depth[s],0,-1):
            t=end if i==1 else self.tag(i-1)
            for b in ((region,) if i==1 else (0,1)):self.up(s,t,b)
            s=t
    def step(self,t):
        if not isinstance(t,tuple):return None
        got=[]
        for a,b in self.rules.get(t[0],[]):
            e={}
            if match(a,t,e):got.append(inst(b,e))
        assert len(got)<=1,('overlap',t)
        return got[0] if got else None
    def scan(self,s,end,region,alphabet,initial,rest):
        # Write initial finite prefix, then constant rest. All cells are checked.
        k=len(initial);leaves=[self.tag(self.H) for _ in range(k+1)]
        self.first(s,leaves[0],region)
        for j,leaf in enumerate(leaves):
            after=self.tag(self.H);new=initial[j] if j<k else rest
            for old in alphabet:self.write(leaf,after,old,new)
            self.advance(after,leaves[min(j+1,k)],end if j>=k-1 else None,region)
    def canon_scan(self):
        start,end=self.tag(0),self.tag(0);self.scan(start,end,0,('0',),[],'0');self.scan(end,start,1,('0',),[],'0');return start

class Machine(Compiler):
    def __init__(self,h,K,trans,word):
        super().__init__(h+1);self.h=h;self.K=K;self.trans=trans;self.word=word
        self.digits=tuple('digit'+str(i) for i in range(K))
        self.tapes=A+tuple('head'+x for x in A)
        self.qs=sorted({'s','A','R'}|{q for q,a in trans}|{q for q,a,d in trans.values()})
        self.disp={q:self.tag(0) for q in self.qs};self.reset=self.tag(0);self.build()
    def build(self):
        reset_clock=self.tag(0)
        word=list(self.word) or ['B'];word[0]='head'+word[0]
        self.go(self.disp['A'],self.reset,root=True)
        self.scan(self.reset,reset_clock,0,self.tapes,word,'B')
        self.scan(reset_clock,self.disp['s'],1,self.digits,[],self.digits[0])
        for q in self.qs:
            if q in ('A','R'):continue
            clock_leaf=self.tag(self.H);tape=self.tag(0);self.first(self.disp[q],clock_leaf,1)
            done,carry=self.tag(self.H),self.tag(self.H)
            for i,d in enumerate(self.digits):
                self.write(clock_leaf,done if i+1<self.K else carry,d,self.digits[(i+1)%self.K])
            self.ascend(done,tape,1);self.advance(carry,clock_leaf,None,1)
            leaf,skip=self.tag(self.H),self.tag(self.H);self.first(tape,leaf,0)
            for a in A:self.write(leaf,skip,a,a)
            self.advance(skip,leaf,None,0)
            for a in A:
                if (q,a) not in self.trans:continue
                q1,w,d=self.trans[q,a];after=self.tag(self.H)
                self.write(leaf,after,'head'+a,'head'+w if d==0 else w)
                if d==0:self.ascend(after,self.disp[q1],0)
                else:
                    hit,out=self.tag(self.H),self.tag(self.H)
                    self.advance(after,hit,None,0,d)
                    for x in A:self.write(hit,out,x,'head'+x)
                    self.ascend(out,self.disp[q1],0)
    def canonical(self):
        n=2**self.h;xs=list(self.word)+['B']*(n-len(self.word));xs[0]='head'+xs[0]
        return self.state(self.disp['s'],(tree(xs),tree([self.digits[0]]*n)),END)

def direct(h,K,trans,word):
    n=2**h;xs=list(word)+['B']*(n-len(word));q='s';p=0
    for ticks in range(K**n):
        if q=='A':return True
        if q=='R' or ticks==K**n-1 or (q,xs[p]) not in trans:return False
        q,w,d=trans[q,xs[p]];xs[p]=w;p+=d
        if not 0<=p<n:return False
    return False

def graph(c,starts):
    seen=set();cycles=[]
    for start in starts:
        path={};t=start
        while t is not None and t not in seen and t not in path:
            path[t]=len(path);t=c.step(t)
        if t in path:cycles.append(list(path)[path[t]:])
        seen.update(path)
    return seen,cycles

def test_scan():
    total=0
    for H in range(2,8):
        c=Compiler(H);s=c.canon_scan();t=c.state(s,tree(['0']*(2**H)),END)
        seen,cycs=graph(c,[t]);assert len(cycs)==1 and t in cycs[0]
        # Every leaf is necessary; one invalid constant must obstruct the cycle.
        for i in range(2**H):
            xs=['0']*(2**H);xs[i]=BAD
            _,cycles=graph(c,[c.state(s,tree(xs),END)]);assert not cycles;total+=1
        print('scan H',H,'tree nodes',2**(H+1)-1,'cycle steps',len(cycs[0]),'rules',sum(map(len,c.rules.values())))
    print('scan single-invalid-leaf tests:',total)

def test_machines():
    rng=Random(66025);fixtures=[({('s','B'):('A','1',0)},''),({('s','B'):('R','1',0)},''),({('s','B'):('s','B',0)},''),({('s','B'):('A','B',-1)},''),({('s','0'):('q','1',1),('q','B'):('A','0',-1)},'0')]
    for _ in range(8):
        t={}
        for q,a in product(('s','q'),A):
            if rng.random()<.8:t[q,a]=(rng.choice(('s','q','A','R')),rng.choice(A),rng.choice((-1,0,1)))
        fixtures.append((t,rng.choice(('','0','1','01'))))
    roots=states=rules=positive=0
    for trans,word in fixtures:
        c=Machine(1,3,trans,word);want=direct(1,3,trans,word);positive+=want
        tape=[BAD]+list(product(c.tapes+(BAD,),repeat=2));clock=[BAD]+list(product(c.digits+(BAD,),repeat=2))
        starts=[c.state(s,(t,z),END) for s,t,z in product(c.disp.values(),tape,clock)]
        seen,cycs=graph(c,starts);assert len(cycs)==int(want),(trans,word,len(cycs),want)
        for cyc in cycs:assert c.canonical() in cyc and any(v[0]==c.reset for v in cyc)
        roots+=len(starts);states+=len(seen);rules+=sum(map(len,c.rules.values()))
    print('machines:',len(fixtures),'root fixtures:',roots,'visited states:',states,'rules:',rules,'accepting cycles:',positive)
    for _ in range(30):
        trans={('s','0'):('s','B',1),('s','B'):('A','1',-1)};h=rng.choice((2,3,4));word='0'*rng.randrange(1,2**h);c=Machine(h,2,trans,word)
        t=c.canonical();_,cycs=graph(c,[t]);assert bool(cycs)==direct(h,2,trans,word)
    print('larger canonical machine checks: 30')
if __name__=='__main__':
    test_scan();test_machines();print('PASS')
