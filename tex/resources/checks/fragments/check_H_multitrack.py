"""D16: marked-context closure and shortening, and native controls.
Random tests are on abstract monadic equation blocks, not native partner tables.
"""
import random
from collections import Counter, defaultdict

# Block equations (side, variable, side, variable, signed pure-height increment).
# Side 0 = parent, side 1 = child. Each listed edge goes from its first
# endpoint to its second. Multiple equations from one link are retained.
BLOCKS = [((0,0,1,0,1),(0,1,1,1,0)),
          ((0,0,1,0,0),(1,0,0,1,0),(0,2,1,2,1)),
          ((0,0,0,1,1),(0,1,1,2,0),(1,0,1,2,0)),
          ((0,0,1,0,0),(0,1,1,1,0),(0,2,1,2,0))]

def edges_for(par, records):
    E=[]
    for v,(p,port) in par.items():
        kind,marks=records[v]
        for k,(s,x,t,y,w) in enumerate(BLOCKS[kind]):
            a=(p if s==0 else v,x); b=(p if t==0 else v,y)
            E.append((a,b,w,marks[k]))
    return E

def weight(E): return sum(w*m for a,b,w,m in E)
def degrees(E):
    ins=Counter(); outs=Counter()
    for a,b,w,m in E:
        if m:
            if m==-1:a,b=b,a
            outs[a]+=1;ins[b]+=1
    assert max([0,*ins.values(),*outs.values()])<=1
    return {v:(outs[v]-ins[v]) for v in ins.keys()|outs.keys() if outs[v]!=ins[v]}

def potential_ok(E):
    adj=defaultdict(list)
    for a,b,w,m in E:adj[a].append((b,w));adj[b].append((a,-w))
    d={}
    for a in adj:
        if a in d:continue
        d[a]=0;todo=[a]
        while todo:
            x=todo.pop()
            for y,w in adj[x]:
                if y in d:
                    if d[y]!=d[x]+w:return False
                else:d[y]=d[x]+w;todo.append(y)
    return True

def check_tree(par,records,ct):
    E=edges_for(par,records); imbalance=degrees(E)
    children=defaultdict(list)
    for v,(p,port) in par.items():children[p].append(v)
    def subtree(v):return {v}|set().union(*(subtree(x) for x in children[v]))
    S={v:subtree(v) for v in [0,*par]}
    def state(v):
        return (par[v][1],records[v],sum(k==1 and a[0] in S[v] for a,k in imbalance.items()),sum(k==-1 and a[0] in S[v] for a,k in imbalance.items()))
    for lower in par:
        upper=par[lower][0]
        while upper in par:
            if state(upper)==state(lower):
                C=S[upper]-S[lower]; pred,port=par[lower]
                Q={v:par[v] for v in C};Q[upper]=(pred,port)
                R={v:records[v] for v in C}
                # Each vertex has a child incoming port 0 and distinct parent-side child ports 1/2.
                used=set()
                for v,(p,k) in Q.items():
                    assert (v,0) not in used and (p,k) not in used
                    used.update(((v,0),(p,k)))
                F=edges_for(Q,R);assert degrees(F)=={}
                delta=sum(sum(e[-1]*m for e,m in zip(BLOCKS[records[v][0]],records[v][1])) for v in C)
                assert weight(F)==delta
                if delta:assert not potential_ok(F)
                # Shorten: connect lower to former parent of upper, preserve weight accounting.
                P={v:e for v,e in par.items() if v not in C};P[lower]=par[upper]
                T={v:e for v,e in records.items() if v not in C}
                G=edges_for(P,T);im=degrees(G)
                assert sorted(im.values())==sorted(imbalance.values())
                assert weight(E)==weight(G)+delta
                ct['nonzero context' if delta else 'zero context']+=1
            upper=par[upper][0]

def randomized():
    rng=random.Random(685);ct=Counter()
    for _ in range(1800):
        n=rng.randrange(3,35);par={};rec={};slots=[(0,1),(0,2)]
        for v in range(1,n):
            p,k=rng.choice(slots);slots.remove((p,k));slots.extend(((v,1),(v,2)))
            par[v]=(p,k);b=rng.randrange(len(BLOCKS));rec[v]=(b,(0,)*len(BLOCKS[b]))
        E=edges_for(par,rec);adj=defaultdict(list);ids=[]
        for v,(b,marks) in rec.items():ids.extend((v,k) for k in range(len(marks)))
        for k,(a,b,w,m) in enumerate(E):adj[a].append((b,k,1));adj[b].append((a,k,-1))
        a=rng.choice(list(adj));seen={a};marks={v:list(m) for v,(b,m) in rec.items()}
        while True:
            opts=[(b,k,s) for b,k,s in adj[a] if b not in seen]
            if not opts:break
            b,k,s=rng.choice(opts);v,i=ids[k];marks[v][i]=s;seen.add(b);a=b
        rec={v:(b,tuple(marks[v])) for v,(b,m) in rec.items()}
        check_tree(par,rec,ct)
    print('random abstract marked trees: 1800;',dict(ct))
    assert ct['zero context']==5909 and ct['nonzero context']==222

# Independent ordinary unification for explicit native controls.
def V(*x):return ('v',*x)
def P(a,b):return ('p',a,b)
def unify(E):
    S={};E=list(E)
    def isv(t):return isinstance(t,tuple) and t[0]=='v'
    def isp(t):return isinstance(t,tuple) and t[0]=='p'
    def walk(t):
        while isv(t) and t in S:t=S[t]
        return t
    def occ(v,t):
        t=walk(t);return t==v or isp(t) and (occ(v,t[1]) or occ(v,t[2]))
    while E:
        a,b=map(walk,E.pop())
        if a==b:continue
        if isv(b) and not isv(a):a,b=b,a
        if isv(a):
            if occ(a,b):return False
            S[a]=b
        elif isp(a) and isp(b):E.extend(zip(a[1:],b[1:]))
        else:return False
    return True

def controls():
    # A native two-variable growth relay: a-((x,y)), a+(((x,x),y)).
    par={i:(i-1,1) for i in range(1,7)};records={i:(0,(1,0)) for i in par}
    ct=Counter();check_tree(par,records,ct);assert ct['nonzero context']
    x,y=V('x'),V('y');assert not unify([(P(x,y),P(P(x,x),y))])
    # A repeated-variable link contains a same-port turn in its variable graph.
    z=V('z');assert unify([(P(x,y),P(z,z))]);assert not unify([(P(x,y),P(z,z)),(x,'c'),(y,'d')])
    print('native growth and repeated-variable turn controls passed')
    # Positive example: six core instances in a chain, alternating two leaf types.
    a=lambda i:P(P(V(i,'x'),V(i,'x')),V(i,'y'))
    b=lambda i:P(V(i,'x'),V(i,'y'))
    E=[(a(i),a(i+1)) for i in range(5)]
    for i in range(6):
        if i%2==0:E.append((b(i),P(P(V(i,'u'),V(i,'u')),V(i,'v'))))
        else:E.append((b(i),P(V(i,'w'),V(i,'w'))))
    assert unify(E)
    print('positive six-core multitrack control passed')
if __name__=='__main__':randomized();controls()
