"""D10 finite marked-tree saturation, independent exact controls."""
from itertools import product


def var(t):return isinstance(t,str) and t.startswith('v')
def ht(t):return 1+max(map(ht,t)) if isinstance(t,tuple) else 0
def vs(t):return {t} if var(t) else set().union(*(vs(x) for x in t)) if isinstance(t,tuple) else set()
def cs(t):return set() if var(t) else set().union(*(cs(x) for x in t)) if isinstance(t,tuple) else {t}
def ev(t,s):return s[t] if var(t) else tuple(ev(x,s) for x in t) if isinstance(t,tuple) else t

def assignments(C,d):
    G={'nil'}|set().union(*(cs(t) for cl in C for t in cl));D=set(G)
    for _ in range(d):D=G|set(product(D,D))
    A=[]
    for cl in C:
        names=sorted(set().union(*(vs(t) for t in cl)))
        rows=set()
        for vals in product(D,repeat=len(names)):
            s=dict(zip(names,vals)); row=tuple(ev(t,s) for t in cl)
            if all(ht(t)<=d for t in row):rows.add(row)
        A.append(rows)
    return A

def patterns(C, I, exposed, d):
    """I symmetric set of ((clause,port),(clause,port)); exposed E-eligible origins.
    States map (root clause,reserved port) to (marks,relation).
    Marks = tuple of (name,origin) in increasing name order; row = (root tuple,marked values).
    Requires I-only H_d; for this test example that hypothesis is proved separately.
    """
    A=assignments(C,d+1)
    S={(i,p):set() for i,cl in enumerate(C) for p in range(-1,len(cl))}
    adj={a:[b for aa,b in I if aa==a] for a in [(i,p) for i,cl in enumerate(C) for p in range(len(cl))]}
    def addmark(m,R,i,q,k):
        mm=tuple(sorted(m+((k,(i,q)),)))
        return mm,frozenset((a,tuple(dict(list(zip(m,v))+[((k,(i,q)),a[q])])[x] for x in mm)) for a,v in R)
    def merge(m,R,n,T,q,r):
        mm=tuple(sorted(m+n))
        rows=set()
        for a,v in R:
            for b,w in T:
                if a[q]==b[r]:
                    f=dict(zip(m,v));f.update(zip(n,w));rows.add((a,tuple(f[x] for x in mm)))
        return mm,frozenset(rows)
    while True:
        changed=False
        for (i,p),old in S.items():
            cur={((),frozenset((a,()) for a in A[i]))}
            for q in range(len(C[i])):
                if q==p:continue
                nxt=set(cur)
                for m,R in cur:
                    used={x[0] for x in m}
                    if (i,q) in exposed:
                        for k in {0,1}-used:nxt.add(addmark(m,R,i,q,k))
                    for j,r in adj[i,q]:
                        for n,T in list(S[j,r]):
                            if used.isdisjoint(x[0] for x in n):nxt.add(merge(m,R,n,T,q,r))
                cur=nxt
            if any(not R for m,R in cur):raise AssertionError('bounded solution hypothesis failed')
            if not cur<=old:old.update(cur);changed=True
        if not changed:break
    out=set()
    for (i,p),states in S.items():
        if p!=-1:continue
        for m,R in states:
            if not m:continue
            rows=sorted({v for a,v in R},key=repr); names={}
            def read(vals):
                if all(isinstance(v,tuple) for v in vals):return (read(tuple(v[0] for v in vals)),read(tuple(v[1] for v in vals)))
                if len(set(vals))==1 and not isinstance(vals[0],tuple):return vals[0]
                assert any(isinstance(v,tuple) for v in vals) and any(not isinstance(v,tuple) for v in vals)
                if vals not in names:names[vals]='v'+str(len(names))
                return names[vals]
            args=tuple(read(tuple(row[k] for row in rows)) for k in range(len(m)))
            out.add((tuple(origin for name,origin in m),args))
    return out,sum(map(len,S.values()))

def main():
    # Two internal ports (x,x); two exposed ports x and (x,c).
    # I includes only positive-to-negative internal links; all internal equations x_i=x_j.
    C=[[('vx','vx'),('vx','vx'),'vx',('vx','c')]]
    I={((0,0),(0,1)),((0,1),(0,0))};E={(0,2),(0,3)}
    out,n=patterns(C,I,E,1)
    # Every connected internal tree is a chain. Both marks share the same variable.
    opts={(0,2):'v0',(0,3):('v0','c')}
    expected={((p,), (t,)) for p,t in opts.items()}
    expected|={((p,q),(t,u)) for p,t in opts.items() for q,u in opts.items()}
    assert out==expected,(out,expected)
    print('unbounded chain:',n,'states;',len(out),'distinct one/two-port tuples; exact closed-form agreement')
    # R repeats z; C exposed pair (x,y) becomes nonlinear after one internal link.
    C=[[('vx','vy'),('vx','vy')],[('vz','vz')]]
    I={((0,0),(1,0)),((1,0),(0,0))}
    out,n=patterns(C,I,{(0,1)},1)
    assert (((0,1),),(('v0','v0'),)) in out and (((0,1),),(('v0','v1'),)) in out
    print('substitution-induced nonlinearity:',n,'states;',len(out),'patterns; correctly detected')
if __name__=='__main__':main()
