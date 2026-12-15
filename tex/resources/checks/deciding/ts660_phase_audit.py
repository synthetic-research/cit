from ts660_s25 import *
from collections import defaultdict

class AuditMachine(Machine):
    def __init__(self,*args):
        self.adv=[]
        super().__init__(*args)
    def advance(self,s,leaf,end,region,direction=1):
        self.adv.append((s,leaf,end,region,direction))
        super().advance(s,leaf,end,region,direction)

def compatible(a,b):
    # Correct for separately freshened linear patterns.
    if isinstance(a,V) or isinstance(b,V):return True
    if isinstance(a,tuple) and isinstance(b,tuple):return all(compatible(x,y) for x,y in zip(a,b))
    return a==b

def scc(g):
    # Reachability intersection sufficient at these finite sizes.
    def reach(a,g):
        seen=set();todo=[a]
        while todo:
            t=todo.pop()
            if t in seen:continue
            seen.add(t);todo.extend(g[t]-seen)
        return seen
    rev={a:set() for a in g}
    for a,bs in g.items():
        for b in bs:rev[b].add(a)
    todo=set(g);out=[]
    while todo:
        a=next(iter(todo));c=reach(a,g)&reach(a,rev);todo-=c;out.append(c)
    return out

def cyclic(g,c):return len(c)>1 or any(a in g[a] for a in c)
def phase_audit(m):
    g={a:set() for a in m.depth};overlap=0
    for tag,rules in m.rules.items():
        for i,(a,b) in enumerate(rules):
            g[tag].add(b[0])
            for x,y in rules[:i]:
                assert not compatible(a,x),(a,x)
                overlap+=1
    outside=set(g)-set(m.disp.values());h={a:g[a]&outside for a in outside}
    loops=0;headers=set()
    for c in scc(h):
        if not cyclic(h,c):continue
        recur=[(a,b,d) for a,b,_,_,d in m.adv if a in c and b in c]
        assert len(recur)==1 and recur[0][2]==1,(c,recur)
        a,b,_=recur[0];assert a in g[b] # write/skip then NEXT
        headers.add(b);loops+=1
    outside-=headers;h={a:g[a]&outside for a in outside}
    assert not any(cyclic(h,c) for c in scc(h))
    # Reset entry has no incoming transitions except accepting dispatch.
    assert {a for a,bs in g.items() if m.reset in bs}=={m.disp['A']}
    return len(g),loops,overlap

def sample(m,rng,i):
    legal=m.tapes+m.digits+(BAD,END,PAD)
    def val(d):
        if d<=0 or rng.random()<.4:return rng.choice(legal)
        return val(d-1),val(d-1)
    f=val(m.H-i+1);c=rng.choice((END,BAD,(END,BAD)))
    for j in range(i):
        sib=val(m.H-j-1);b=rng.choice((L,R,'wrong'))
        c=(b,(c,pad(max(0,3*j+1+rng.choice((0,0,0,-1,1))),sib)))
        if rng.random()<.12:c=rng.choice((END,BAD,(c,BAD)))
    return f,c

def main():
    rng=Random(66029)
    fixtures=[({('s','B'):('A','1',0)},''),({('s','B'):('R','1',0)},''),({('s','B'):('s','B',0)},''),({('s','B'):('A','B',-1)},''),({('s','0'):('q','1',1),('q','B'):('A','0',-1)},'0')]
    for _ in range(8):
        t={}
        for q,a in product(('s','q'),A):
            if rng.random()<.8:t[q,a]=(rng.choice(('s','q','A','R')),rng.choice(A),rng.choice((-1,0,1)))
        fixtures.append((t,rng.choice(('','0','1','01'))))
    phases=loops=pairs=starts=states=cycles=0
    for h in (1,2,3):
        for trans,word in fixtures:
            m=AuditMachine(h,3,trans,word);p,l,o=phase_audit(m);phases+=p;loops+=l;pairs+=o
            seeds=[m.canonical()]
            for tag,i in m.depth.items():
                for _ in range(30):seeds.append(m.state(tag,*sample(m,rng,i)))
            seen,cycs=graph(m,seeds)
            want=direct(h,3,trans,word);assert len(cycs)==int(want)
            for cyc in cycs:
                assert m.canonical() in cyc and sum(t[0]==m.reset for t in cyc)==1
            starts+=len(seeds);states+=len(seen);cycles+=len(cycs)
    print(f'{len(fixtures)*3} compilers, {phases} phase tags, {loops} recurrent scan SCCs, {pairs} pairwise guard checks')
    print(f'{starts} starts across all phase tags (including canonical), {states} visited states, {cycles} accepting cycles; PASS')
if __name__=='__main__':main()
