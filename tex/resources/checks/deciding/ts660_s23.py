"""Study 23 finite checks: one-hole frame semantics and two-field root compiler.
Python 3 stdlib, no other files required. Does not implement Buchi saturation.
"""
from itertools import product
from functools import lru_cache
from random import Random
from dataclasses import dataclass
@dataclass(frozen=True)
class V:
    name: str
X,Y=V('X'),V('Y')
BAD='?'; NIL='nil'; PAD='pad'; A=('0','1','B')
def match(p,t,e):
    if isinstance(p,V):
        if p in e:return e[p]==t
        e[p]=t;return True
    if isinstance(p,tuple):return isinstance(t,tuple) and match(p[0],t[0],e) and match(p[1],t[1],e)
    return p==t
def sub(p,e):
    if isinstance(p,V):return e[p]
    if isinstance(p,tuple):return tuple(sub(v,e) for v in p)
    return p
def size(t):return 1+sum(map(size,t)) if isinstance(t,tuple) else 1
def height(t):return 1+max(map(height,t)) if isinstance(t,tuple) else 0
def vars_at(t,d=0):
    if isinstance(t,V):yield (t,d)
    elif isinstance(t,tuple):
        yield from vars_at(t[0],d+1);yield from vars_at(t[1],d+1)
def check(a,b,conserve=False):
    x,y=list(vars_at(a)),list(vars_at(b))
    assert len(x)==len(set(v for v,d in x)) and len(y)==len(set(v for v,d in y)) and dict(x)==dict(y)
    if conserve:assert size(a)==size(b)
def contains_var(t):return any(vars_at(t))
def ground_sub(t):
    if not contains_var(t):yield t
    if isinstance(t,tuple):
        for x in t:yield from ground_sub(x)
def plug(frames,t):
    for side,g in reversed(frames):t=(t,g) if side==0 else (g,t)
    return t
def decomp(t):
    if isinstance(t,V):return ()
    assert isinstance(t,tuple)
    if contains_var(t[0]):return ((0,t[1]),)+decomp(t[0])
    return ((1,t[0]),)+decomp(t[1])
def pop_frame(rep,wanted):
    fs,g=rep;sibside,sib=wanted
    if not fs:
        if isinstance(g,tuple) and g[1-sibside]==sib:return (),g[sibside]
        return None
    (side,h),*tail=fs;tail=tuple(tail)
    if side==sibside:return (tail,g) if h==sib else None
    return ((),h) if plug(tail,g)==sib else None
def macro(rep,a,b):
    if not contains_var(a):return ((),b) if plug(*rep)==a else None
    for f in decomp(a):
        rep=pop_frame(rep,f)
        if rep is None:return None
    return decomp(b)+rep[0],rep[1]
def cyclic(nodes,adj):
    colour={}
    def dfs(v):
        colour[v]=1
        for w in adj(v):
            if colour.get(w)==1:return True
            if w not in colour and dfs(w):return True
        colour[v]=2;return False
    return any(v not in colour and dfs(v) for v in nodes)
@lru_cache(None)
def universe(h):
    g=('a','b',BAD)
    return g if h==0 else g+tuple(product(universe(h-1),repeat=2))
def onehole_tests():
    rng=Random(66023); cases=steps=reps=pos=0
    for _ in range(220):
        h=2;D=universe(h);rules=[]
        for j in range(rng.randint(1,5)):
            if rng.random()<.2:a,b=rng.choice(D),rng.choice(D)
            else:
                d=rng.randint(0,h)
                def pat():return plug(tuple((rng.randrange(2),rng.choice(universe(h-i-1))) for i in range(d)),X)
                a,b=pat(),pat()
            check(a,b);rules.append((a,b))
        frames={f for rule in rules for t in rule if contains_var(t) for f in decomp(t)}
        G={BAD}|{g for rule in rules for t in rule for g in ground_sub(t)}
        @lru_cache(None)
        def enc(t):
            rs=[((),t)] if t in G else []
            if isinstance(t,tuple):
                for s in (0,1):
                    f=(s,t[1-s])
                    if f in frames:rs.extend(((f,)+fs,g) for fs,g in enc(t[s]))
            return rs
        sup={t for t in D if enc(t)}
        def successors(t):
            for a,b in rules:
                e={}
                if match(a,t,e):yield sub(b,e)
        for t in sup:
            for r in enc(t):
                reps+=1
                for a,b in rules:
                    e={};want=sub(b,e) if match(a,t,e) else None
                    got=macro(r,a,b)
                    assert (got is None)==(want is None)
                    if got is not None:
                        assert plug(*got)==want and got in enc(want)
                    steps+=1
        yes=cyclic(D,successors);yes2=cyclic(sup,successors)
        assert yes==yes2
        pos+=yes;cases+=1
    print('one-hole:',cases,'families;',pos,'cyclic;',reps,'representations;',steps,'frame macro checks; PASS')

def pad(n,t):
    for _ in range(n):t=(PAD,t)
    return t
def stack(xs):
    t=NIL
    for a in reversed(xs):t=(a,t)
    return t
def state(tag,L,R):return tag,(L,R)
class Compiler:
    def __init__(self,S,B,trans,word):
        self.S=S;self.B=B;self.L=S+B;self.trans=trans;self.word=word
        self.rules={};self.cuts={};self.qs=sorted({'s','A','R'}|{q for q,a in trans}|{q for q,a,d in trans.values()})
        self.build()
    def tag(self,kind,j,*data):
        t=':'.join(map(str,(kind,j,*data)));self.cuts[t]=j;return t
    def dispatch(self,q,i):return self.tag('d',i,q)
    def emit(self,s,t,l,r,l2,r2):
        i,j=self.cuts[s],self.cuts[t];a=state(s,pad(self.L-i,l),pad(i,r));b=state(t,pad(self.L-j,l2),pad(j,r2))
        check(a,b,True);assert len(list(vars_at(a)))<=2
        self.rules.setdefault(s,[]).append((a,b))
    def go(self,s,t,left_empty=False,right_empty=False):
        assert self.cuts[s]==self.cuts[t]
        l=NIL if left_empty else X;r=NIL if right_empty else Y;self.emit(s,t,l,r,l,r)
    def right(self,s,t,a,b):
        assert self.cuts[t]==self.cuts[s]+1
        self.emit(s,t,X,(a,Y),(b,X),Y)
    def left(self,s,t,a):
        assert self.cuts[t]==self.cuts[s]-1
        self.emit(s,t,(a,X),Y,X,(a,Y))
    def write(self,s,t,a,b):
        assert self.cuts[t]==self.cuts[s]
        self.emit(s,t,X,(a,Y),X,(b,Y))
    def build(self):
        S,L=self.S,self.L;target=list(self.word)+['B']*(S-len(self.word))+['0']*self.B
        reset=lambda j:self.tag('reset-left',j);clear=lambda j:self.tag('reset-write',j);back=lambda j:self.tag('reset-back',j)
        for j in range(1,L):
            for a in A:self.left(reset(j),reset(j-1),a)
        self.go(reset(0),clear(0),left_empty=True)
        for j,b in enumerate(target):
            for a in A:self.right(clear(j),clear(j+1),a,b)
        self.go(clear(L),back(L),right_empty=True)
        for j in range(L,0,-1):
            for a in A:self.left(back(j),back(j-1),a)
        self.go(back(0),self.dispatch('s',0),left_empty=True)
        for q,i in product(self.qs,range(S)):
            d=self.dispatch(q,i)
            if q=='A':self.go(d,reset(i));continue
            if q=='R':continue
            seek=lambda j:self.tag('seek',j,q,i);carry=lambda j:self.tag('carry',j,q,i);ret=lambda j:self.tag('return',j,q,i)
            self.go(d,seek(i))
            for j in range(i,S):
                for a in A:self.right(seek(j),seek(j+1),a,a)
            self.go(seek(S),carry(S))
            for j in range(S,L):
                self.write(carry(j),ret(j),'0','1')
                if j+1<L:self.right(carry(j),carry(j+1),'1','0')
            for j in range(L-1,i,-1):
                for a in A:self.left(ret(j),ret(j-1),a)
            sim=self.tag('sim',i,q);self.go(ret(i),sim)
            for a in A:
                if (q,a) not in self.trans:continue
                q1,b,m=self.trans[q,a]
                if not 0<=i+m<S:continue
                if m==1:self.right(sim,self.dispatch(q1,i+1),a,b)
                elif m==0:self.write(sim,self.dispatch(q1,i),a,b)
                else:
                    tmp=self.tag('written',i,q,a);self.write(sim,tmp,a,b)
                    for z in A:self.left(tmp,self.dispatch(q1,i-1),z)
    def step(self,t):
        got=[]
        for a,b in self.rules.get(t[0],[]):
            e={}
            if match(a,t,e):got.append(sub(b,e))
        assert len(got)<=1
        return got[0] if got else None
    def canon(self):
        vals=list(self.word)+['B']*(self.S-len(self.word))+['0']*self.B
        return state(self.dispatch('s',0),pad(self.L,NIL),stack(vals))

def direct(S,B,trans,word):
    q='s';i=0;tape=list(word)+['B']*(S-len(word))
    for clock in range(2**B):
        if q=='A':return True
        if q=='R' or clock==2**B-1 or (q,tape[i]) not in trans:return False
        q,b,m=trans[q,tape[i]];tape[i]=b;i+=m
        if not 0<=i<S:return False
    return False
@lru_cache(None)
def stacks(n):
    if n==0:return (NIL,BAD)
    return (NIL,BAD)+tuple(product(A+(BAD,),stacks(n-1)))
def exhaust(c):
    seen=set();count=0;cycs=[]
    for tag,i in c.cuts.items():
        for l,r in product(stacks(i),stacks(c.L-i)):
            t=state(tag,pad(c.L-i,l),pad(i,r));count+=1
            if t in seen:continue
            path={}
            while t is not None and t not in seen and t not in path:
                path[t]=len(path);t=c.step(t)
            if t in path:cycs.append(list(path)[path[t]:])
            seen.update(path)
    assert count==len(seen)
    return count,cycs

def twohole_tests():
    rng=Random(66024);fixtures=[(1,2,{('s','B'):('A','1',0)},''),(1,2,{('s','B'):('R','1',0)},''),(1,2,{('s','B'):('s','B',0)},''),(1,2,{('s','B'):('A','B',1)},''),(2,2,{('s','0'):('q','1',1),('q','B'):('A','0',-1)},'0'),(2,2,{('s','B'):('s','B',0)},'')]
    for _ in range(8):
        S=rng.choice((1,2));t={}
        for q,a in product(('s','q'),A):
            if rng.random()<.85:t[q,a]=(rng.choice(('s','q','A','R')),rng.choice(A),rng.choice((-1,0,1)))
        fixtures.append((S,2,t,rng.choice(('','0','1'))))
    ns=nr=ny=0
    for S,B,t,w in fixtures:
        c=Compiler(S,B,t,w);n,cs=exhaust(c);want=direct(S,B,t,w);assert len(cs)==int(want),(S,t,w,len(cs),want)
        for cyc in cs:assert c.canon() in cyc and any(v[0].startswith('reset-left:') for v in cyc)
        ns+=n;nr+=sum(map(len,c.rules.values()));ny+=want
    print('two-hole:',len(fixtures),'machines;',ns,'quotient states;',nr,'rules;',ny,'accepting cycles; PASS')
if __name__=='__main__':
    onehole_tests();twohole_tests()
