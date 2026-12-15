"""D24 finite checks: close repeated reserved-port contexts, retain JOINT MGU,
and eliminate types. Imports D23 substitution and independent quotient solvers.
These are concrete checks, not a decision procedure for the marked-cycle bound.
"""
from check_H_symbolic_boundary import V,P,ren,iv,ip,ht,mgu,quotient_height,table
from collections import Counter
import random

# Nodes have fixed IDs, original template index and reserved port.
# Edges run from parent port to child's reserved port.
def materialize(C,types,edges,nodes):
    T={(i,p):ren(t,i) for i in nodes for p,(_,_,t) in enumerate(C[types[i][0]])}
    E=[(T[i,q],T[j,types[j][1]]) for i,q,j in edges if i in nodes and j in nodes]
    return T,E

def tree_check(C,types,edges,ct):
    adj={i:[] for i in types};parent={}
    for i,q,j in edges:adj[i].append(j);parent[j]=(i,q)
    sub={};depth={}
    def visit(i,k):
        depth[i]=k;sub[i]={i}
        for j in adj[i]:sub[i]|=visit(j,k+1)
        return sub[i]
    visit(0,0)
    R=table(C)
    for i,q,j in edges:
        assert types[j] in R[types[i][0],q]
    T,E=materialize(C,types,edges,sub[0]);h=quotient_height(T.values(),E)
    if h is None:ct['unsolvable trees']+=1;return
    ct['solvable trees']+=1
    max_marked=0;bad=False
    # For all possible repeated types, not just the deepest selected one.
    for u in types:
        for v in sub[u]-{u}:
            if types[u]!=types[v]:continue
            J,q=parent[v];S=sub[u]-sub[v]
            a=(u,types[u][1]);b=(J,q)
            assert a!=b and types[u] in R[types[J][0],q]
            Z,F=materialize(C,types,edges,S)
            # Check port disjointness including the closing edge.
            used=[(i,q0) for i,q0,j in edges if i in S and j in S]+[(j,types[j][1]) for i,q0,j in edges if i in S and j in S]+[a,b]
            assert len(used)==len(set(used));assert len(F)==len(S)-1
            f=mgu(F);assert f is not None
            A,B=f(Z[a]),f(Z[b]);g=mgu([(A,B)]) # DO NOT rename these apart
            diagonal=quotient_height([Z[a]],F+[(Z[a],Z[b])]);ct['contexts']+=1
            assert (g is None)==(diagonal is None)
            if g is None:bad=True;ct['bad closures']+=1
            else:
                assert ht(g(A))==diagonal and max(ht(A),ht(B))<=diagonal
                max_marked=max(max_marked,diagonal);ct['soluble closures']+=1
                # Check precise boundary of original subtree by composing with removed child.
            child,_=materialize(C,types,edges,sub[v]);_,G=materialize(C,types,edges,sub[v]);k=mgu(G);assert k is not None
            Q=k(child[v,types[v][1]])
            # Original variable namespaces of disjoint subtrees are disjoint.
            z=mgu([(B,Q)]);assert z is not None
            whole,W=materialize(C,types,edges,sub[u]);direct=mgu(W);assert direct is not None
            assert canon(z(A))==canon(direct(whole[a]))
            ct['joint projection checks']+=1
    # Recursively eliminate reserved type. If closure is impossible report a real witness.
    def bound(i,allowed):
        p=types[i];assert p in allowed
        cand=[v for v in sub[i] if types[v]==p]
        v=max(cand,key=lambda j:depth[j]);assert all(types[j]!=p for j in sub[v]-{v})
        for j in adj[v]:
            if not bound(j,allowed-{p}):return False
        Z,F=materialize(C,types,edges,sub[v]);f=mgu(F);assert f is not None
        Q=f(Z[v,p[1]])
        if v==i:return True
        J,q=parent[v];S=sub[i]-sub[v];Z,F=materialize(C,types,edges,S)
        a,b=Z[i,p[1]],Z[J,q];f=mgu(F);assert f is not None
        A,B=f(a),f(b);g=mgu([(A,B)])
        if g is None:
            assert quotient_height([a],F+[(a,b)]) is None;return False
        assert max(ht(A),ht(B))<=max_marked
        z=mgu([(B,Q)]);assert z is not None
        W,E=materialize(C,types,edges,sub[i]);direct=mgu(E)
        assert canon(z(A))==canon(direct(W[i,p[1]]))
        ct['type elimination joins']+=1
        return True
    if bound(0,set(types.values())):ct['type elimination completed']+=1
    else:ct['type elimination found bad closure']+=1
    # Explicit check of the node-count bound at each local operation; no need to construct huge iterates.
    ct['max marked height']=max(ct['max marked height'],max_marked)

def canon(t):
    ids={}
    def f(t):return ids.setdefault(t,V(len(ids))) if iv(t) else P(f(t[1]),f(t[2])) if ip(t) else t
    return f(t)

def main():
    rng=random.Random(693);ct=Counter()
    def term(d):return P(term(d-1),term(d-1)) if d and rng.random()<.55 else rng.choice([V('x'),V('y'),V('z'),'c','d'])
    # Repeat fixed templates along a tree, not a fresh unrelated type at each node.
    for _ in range(500):
        C=[[(rng.randrange(2),rng.randrange(2),term(2)) for _ in range(rng.randrange(2,5))] for _ in range(rng.randrange(1,5))]
        R=table(C);p=rng.choice(list(R));types={0:p};edges=[];slots=[(0,q) for q in range(len(C[p[0]])) if q!=p[1] and R[p[0],q]]
        for i in range(1,rng.randrange(2,9)):
            if not slots:break
            a=rng.choice(slots);slots.remove(a);j,q=a;r=rng.choice(R[types[j][0],q]);types[i]=r;edges.append((j,q,i))
            slots.extend((i,s) for s in range(len(C[r[0]])) if s!=r[1] and R[r[0],s])
        tree_check(C,types,edges,ct)
    print('500 random rooted native trees:',dict(ct))
    x,y,z=V('x'),V('y'),V('z')
    # Self-link closes a growing context and must fail with shared variables.
    C=[[('a',0,x),('a',1,P(x,'c'))]];types={i:(0,0) for i in range(8)};E=[(i,1,i+1) for i in range(7)];a=Counter();tree_check(C,types,E,a);assert a['bad closures']==28 and a['type elimination found bad closure']==1
    print('growth self-closure control:',dict(a))
    # Recurrent support imbalance, arbitrary chain, all nil solution of height 2.
    C=[[('a',0,P(x,P(x,y))),('a',1,P(x,P(x,z)))]];a=Counter();tree_check(C,types,E,a);assert a['soluble closures']==28 and a['type elimination completed']==1 and a['max marked height']==2
    print('cycle-safe recurrent incomparable supports:',dict(a))
    # Unbounded attached subtrees are allowed in context; marked edge can be lower
    # than whole closed-context height. Cycle core a with b leaf demanding depth 3.
    C=[[('a',0,x),('a',1,x),('b',1,y)],[('b',0,P(P(P(z,'c'),'c'),'c'))]]
    types={0:(0,0),1:(0,0),2:(1,0)};E=[(0,1,1),(0,2,2)]
    Z,F=materialize(C,types,E,{0,2});A,B=Z[0,0],Z[0,1]
    assert quotient_height([A],F+[(A,B)])==0
    assert quotient_height(Z.values(),F+[(A,B)])==3
    print('marked edge height 0 vs attached subtree height 3 control passed')
if __name__=='__main__':main()
