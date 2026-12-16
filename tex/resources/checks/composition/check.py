from dataclasses import dataclass
from functools import lru_cache
from collections import Counter
from itertools import product
@dataclass(frozen=True)
class V:
    n:int

def vs(t):
    if isinstance(t,V):yield t
    elif isinstance(t,tuple):
        yield from vs(t[0]);yield from vs(t[1])
def subst(t,e):
    if isinstance(t,V):return e.get(t,t)
    if isinstance(t,tuple):return tuple(subst(x,e) for x in t)
    return t
def norm(a,b):
    e={x:V(i) for i,x in enumerate(vs(a))};return subst(a,e),subst(b,e)
def compose(f,g):
    a,b=f;c,d=g
    e={x:V(i+len(list(vs(a)))) for i,x in enumerate(vs(c))}
    c,d=subst(c,e),subst(d,e)
    l,r={},{}
    def merge(x,y):
        if isinstance(x,V):l[x]=y;return True
        if isinstance(y,V):r[y]=x;return True
        if isinstance(x,tuple) and isinstance(y,tuple):return merge(x[0],y[0]) and merge(x[1],y[1])
        return x==y
    if not merge(b,c):return None
    # Disjoint linear inputs: images never contain variables bound by the other map.
    return norm(subst(a,l),subst(d,r))
# When both sides are variables, merge chooses the second variable as representative.
@lru_cache(None)
def shapes(h):
    a=('?', 'a','b')
    if h==0:return a
    return a+tuple(product(shapes(h-1),repeat=2))
def pattern(t):
    n=0
    def walk(t):
        nonlocal n
        if t=='?':n+=1;return V(n-1)
        if isinstance(t,tuple):return tuple(map(walk,t))
        return t
    return walk(t)
def k(t):return len(list(vs(t)))
def size(t):return 1+sum(map(size,t)) if isinstance(t,tuple) else 1
def depth(t,i=0):
    if isinstance(t,V):yield t,i
    elif isinstance(t,tuple):
        yield from depth(t[0],i+1);yield from depth(t[1],i+1)
def valid(f):
    a,b=f;x,y=list(depth(a)),list(depth(b));assert len(x)==len(set(v for v,d in x))==len(y)==len(set(v for v,d in y));assert dict(x)==dict(y)

def bound(m,n):
    return 0 if min(m,n)==0 else max(m,n,m+n-2)
ps=[pattern(t) for t in shapes(2)];count=Counter();mx=Counter()
for a,b in product(ps,repeat=2):
    f=compose((a,a),(b,b))
    if f is None:continue
    assert f[0]==f[1];valid(f);m,n=k(a),k(b);z=k(f[0]);assert z<=bound(m,n);count[m,n]+=1;mx[m,n]=max(mx[m,n],z)
print('overlay:',len(ps),'patterns;',len(ps)**2,'ordered pairs;',sum(count.values()),'successful; all bounds pass')
print('max for (2,2), (2,3), (3,3):',mx[2,2],mx[2,3],mx[3,3])

# Fresh compact DFS compiler: phase tags depend only on depth and enter/turn/done.
def pad(n,t):
    for _ in range(n):t=('pad',t)
    return t
@lru_cache(None)
def ballast(n):
    if n==1:return 'ballast'
    a=2*((n-3)//4)+1;return ballast(a),ballast(n-1-a)
def state(D,tag,i,f,c):return (tag,(ballast(1+3*D*D-D-3*i*i+i),(pad(2*D+i,f),pad(2*D-2*i,c))))
X,Y,Z=V(0),V(1),V(2)
def tag(p,i):return p+str(i)
def move(D,i,b,start,end):
    f,c=(X,Y),Z;g,d=(X if b==0 else Y),(("L" if b==0 else "R"),(Z,pad(3*i+1,Y if b==0 else X)))
    return state(D,start,i,f,c),state(D,end,i+1,g,d)
def scanner(D):
    rules={}
    def add(a,b,f):
        valid(f);assert k(f[0])<=3 and size(f[0])==size(f[1]);rules[a,b]=f
    for i in range(D):
        add(tag('e',i),tag('e',i+1),move(D,i,0,tag('e',i),tag('e',i+1)))
        add(tag('t',i),tag('e',i+1),move(D,i,1,tag('t',i),tag('e',i+1)))
        add(tag('d',i+1),tag('t',i),move(D,i,0,tag('t',i),tag('d',i+1))[::-1])
        add(tag('d',i+1),tag('d',i),move(D,i,1,tag('d',i),tag('d',i+1))[::-1])
    a,b=tag('e',D),tag('d',D);add(a,b,(state(D,a,D,X,Y),state(D,b,D,X,Y)))
    def walk(i):
        if i==D:yield tag('e',D),tag('d',D);return
        yield tag('e',i),tag('e',i+1);yield from walk(i+1);yield tag('d',i+1),tag('t',i)
        yield tag('t',i),tag('e',i+1);yield from walk(i+1);yield tag('d',i+1),tag('d',i)
    start=state(D,tag('e',0),0,X,'end');f=(start,start)
    steps=0
    for edge in walk(0):
        f=compose(f,rules[edge]);assert f is not None;valid(f);steps+=1
    end=state(D,tag('d',0),0,X,'end');f=compose(f,(end,end));valid(f)
    def full(i,it):return next(it) if i==0 else (full(i-1,it),full(i-1,it))
    t=full(D,iter(V(i) for i in range(2**D)))
    assert f==(state(D,tag('e',0),0,t,'end'),state(D,tag('d',0),0,t,'end'))
    print('DFS D=',D,'rules=',len(rules)+2,'path steps=',steps+2,'residual variables=',k(f[0]),'PASS')
for d in range(1,7):scanner(d)
