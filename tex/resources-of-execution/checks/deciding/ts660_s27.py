"""H5: weighted nondecreasing-stack summaries for one-hole balanced cycles.
Uses Study 23's term syntax, but an explicit finite microcompiler and a new
weighted saturation. Compares minimum positive weight to ground-graph BFS.
"""
from ts660_s23 import V,X,match,sub,plug,decomp,ground_sub,contains_var,universe,check
from collections import defaultdict,deque
from random import Random
from functools import lru_cache
from itertools import product
INF=10**30
class PDA:
    def __init__(self,rules):
        self.F={('F',s,g) for a,b in rules for t in (a,b) if contains_var(t) for s,g in decomp(t)}
        self.G={('G',g) for a,b in rules for t in (a,b) for g in ground_sub(t)}|{('G','?')}
        self.A=self.F|self.G;self.trans=[];self.n=1
        for a,b in rules:
            check(a,b);p=self.new();self.jump(0,p)
            if contains_var(a):
                for s,g in decomp(a):
                    q=self.new();self.pop(p,q,s,g);p=q
                for s,g in reversed(decomp(b)):
                    q=self.new()
                    for z in self.A:self.emit(p,z,q,(('F',s,g),z))
                    p=q
            else:
                q=self.new();self.eq(p,q,a,b);p=q
            self.jump(p,0,1)
    def new(self):q=self.n;self.n+=1;return q
    def emit(self,p,a,q,word,w=0):self.trans.append(((p,a),q,word,w))
    def jump(self,p,q,w=0):
        for a in self.A:self.emit(p,a,q,(a,),w)
    @lru_cache(None)
    def reps(self,t):
        ans=[(('G',t),)] if ('G',t) in self.G else []
        if isinstance(t,tuple):
            for s in (0,1):
                f=('F',s,t[1-s])
                if f in self.F:ans.extend((f,)+r for r in self.reps(t[s]))
        return ans
    def eq(self,p,q,t,out):
        for word in self.reps(t):
            v=p
            for z in word[:-1]:
                n=self.new();self.emit(v,z,n,());v=n
            self.emit(v,word[-1],q,(('G',out),))
    def pop(self,p,q,s,g):
        for f in self.F:
            _,side,h=f
            if side==s:
                if h==g:self.emit(p,f,q,())
            else:
                v=self.new();self.emit(p,f,v,());self.eq(v,q,g,h)
        for z in self.G:
            h=z[1]
            if isinstance(h,tuple) and h[1-s]==g:self.emit(p,z,q,(('G',h[s]),))
    def minimum(self):
        # Weighted paths at constant endpoint height, never below that height.
        # Two bits distinguish zero cost from positive cost. Sparse relaxation.
        d={};out=defaultdict(dict);inc=defaultdict(dict);todo=deque()
        push=defaultdict(list);pop=defaultdict(list)
        def add(a,b,f,w):
            key=(a,b,f)
            if w<d.get(key,INF):
                d[key]=w;out[a][b,f]=w;inc[b][a,f]=w;todo.append((a,b,f,w))
        heads=set()
        for a,q,word,w in self.trans:
            heads.add(a)
            if len(word)==0:pop[a].append((q,w))
            elif len(word)==1:
                b=(q,word[0]);heads.add(b);add(a,b,bool(w),w)
            else:
                assert word[1]==a[1];b=(q,word[0]);heads.add(b);push[b].append((a,w))
        for a in heads:add(a,a,False,0)
        while todo:
            a,b,f,w=todo.popleft()
            if d[a,b,f]!=w:continue
            for (c,g),v in list(inc[a].items()):add(c,b,f or g,v+w)
            for (c,g),v in list(out[b].items()):add(a,c,f or g,w+v)
            for c,v in push[a]:
                for q,z in pop[b]:add(c,(q,c[1]),bool(v+w+z),v+w+z)
        return min((w for (a,b,f),w in d.items() if a==b and f),default=None),len(d)

def ground_min(rules,H):
    D=universe(H);adj={}
    for t in D:
        targets=set()
        for a,b in rules:
            e={}
            if match(a,t,e):targets.add(sub(b,e))
        assert all(u in D for u in targets)
        adj[t]=targets
    best=INF
    for t in D:
        todo=deque((u,1) for u in adj[t]);seen=set()
        while todo:
            u,d=todo.popleft()
            if d>=best:continue
            if u==t:best=d;break
            if u in seen:continue
            seen.add(u);todo.extend((v,d+1) for v in adj[u])
    return None if best==INF else best

def main():
    r=Random(66027);n=positive=entries=trans=0
    for i in range(100):
        H=1 if i<60 else 2;D=universe(H);rules=[]
        for _ in range(r.randrange(1,5)):
            if r.random()<.3:rules.append((r.choice(D),r.choice(D)))
            else:
                depth=r.randrange(H+1)
                def pat():return plug(tuple((r.randrange(2),r.choice(universe(H-j-1))) for j in range(depth)),X)
                rules.append((pat(),pat()))
        c=PDA(rules);got,k=c.minimum();want=ground_min(rules,H)
        assert got==want,(rules,got,want)
        n+=1;positive+=got is not None;entries+=k;trans+=len(c.trans)
    print(f'{n} one-hole families; {positive} cyclic; {trans} pushdown transitions; {entries} weighted summaries; exact minima agree; PASS')
if __name__=='__main__':main()
