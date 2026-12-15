"""Finite rational cone checks of C4.9's lifting/coverage identities.
Uses C4.6 check_count_cones.py on PYTHONPATH. Not a native execution oracle.
"""
from itertools import product
from functools import lru_cache
from collections import Counter, defaultdict
from check_count_cones import solutions
import random

Z=(0,0)

def add(a,b):return tuple(x+y for x,y in zip(a,b))

def family(rng):
    out=[]
    for _ in range(rng.randint(1,3)):
        A=[];M=set()
        for j in range(rng.randint(0,4)):
            a=rng.choice([(x,y) for x,y in product(range(3),repeat=2) if x or y])
            A.append(a)
            if rng.randrange(2):M.add(j)
        out.append((A,M))
    @lru_cache(None)
    def membership(v):
        if v==Z:return (),()
        C=[];D=[]
        for i,(A,M) in enumerate(out):
            Q=list(solutions(A,v))
            if Q:C.append(i)
            if any(any(q[j]>0 for j in M) for q in Q):D.append(i)
        return tuple(C),tuple(D)
    return membership

def lifts(C,D,a,b):
    ca,da=C(a);cb,db=D(b)
    # Test with a marker: left/right marked cone.
    marked={('L',i) for i in da}|{('R',j) for j in db}
    # Plain-free lifts: constrain every nonzero projection.
    bare=set()
    if b==Z:bare.update(('L0',i) for i in ca)
    elif a==Z:bare.update(('R0',j) for j in cb)
    else:bare.update(('LR',i,j) for i in ca for j in cb)
    return marked,bare

def main():
    rng=random.Random(713);ct=Counter();vs=list(product(range(4),repeat=2))
    for _ in range(60):
        C,D=family(rng),family(rng);buckets=defaultdict(list)
        for a,b in product(vs,repeat=2):
            if a==b==Z:continue
            ca,da=C(a);cb,db=D(b)
            # Independently enumerate possible decompositions into one
            # projected clause per side (zero if its projection is zero).
            # A marked projection is permitted only if nonzero and outside C.
            options=[]
            for ma,mb in product((False,True),repeat=2):
                if (ma and a==Z) or (mb and b==Z):continue
                if da or db or (ma and ca) or (mb and cb):continue
                options.append((ma,mb))
            marked,bare=lifts(C,D,a,b)
            assert bool(marked)==(not options)
            assert bool(marked or bare)==(not any(ma or mb for ma,mb in options))
            # Exact-focus test has no marked distinction; one violated
            # projection is necessary and sufficient.
            exact={('EL',i) for i in ca}|{('ER',j) for j in cb}
            assert bool(exact)==(not (not ca and not cb))
            ct['support coverage comparisons']+=2;ct['exact coverage comparisons']+=1
            for key in sorted(marked|bare|exact):buckets[key].append((a,b))
        for key,vals in buckets.items():
            for _ in range(min(30,len(vals)**2)):
                a,b=rng.choice(vals);c,d=rng.choice(vals);s,t=add(a,c),add(b,d)
                marked,bare=lifts(C,D,s,t);cs,_=C(s);ctt,_=D(t)
                exact={('EL',i) for i in cs}|{('ER',j) for j in ctt}
                assert key in marked|bare|exact
                ct['addition closure comparisons']+=1
    print(dict(ct))
if __name__=='__main__':main()
