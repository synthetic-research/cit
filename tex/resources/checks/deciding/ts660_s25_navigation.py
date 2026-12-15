"""Additional H4 test; requires the published ts660_s25.py beside this file."""
from itertools import product
from ts660_s25 import Compiler, pad, unpad, tree, END, BAD, L, R

def rank(c,H):
    value=0
    for i in range(H-1,-1,-1):
        if not isinstance(c,tuple) or c[0] not in (L,R):break
        marker,frame=c
        if not isinstance(frame,tuple) or unpad(3*i+1,frame[1]) is None:break
        value|=(marker==R)<<(H-1-i)
        c=frame[0]
    return value

def contexts(H):
    # At each depth choose direction, valid or malformed sibling padding,
    # or invalid frame marker. Vary base and sibling contents independently.
    xs=[END,BAD]
    for i in range(H):
        valid=tree(['0']*(2**(H-i-1)))
        frames=[(L,pad(3*i+1,valid)),(R,pad(3*i+1,valid)),
                (L,pad(3*i+1,BAD)),(R,pad(3*i+1,BAD)),
                (L,BAD),(R,BAD),(BAD,pad(3*i+1,valid))]
        xs=[(tag,(old,sib)) for old,(tag,sib) in product(xs,frames)]+[BAD]
    return xs

n=success=stuck=exit_count=0
for H in range(2,5):
    cs=contexts(H)
    for region,direction in product((0,1),(-1,1)):
        c=Compiler(H);s,t,e=c.tag(H),c.tag(H),c.tag(0)
        c.advance(s,t,e,region,direction)
        for ctx,focus in product(cs,('0',BAD)):
            u=c.state(s,focus,ctx);n+=1
            for j in range(2*H+2):
                u=c.step(u)
                if u is None:stuck+=1;break
                if u[0]==t:
                    # Target is a leaf (context has zero external padding).
                    newctx=u[1][1][1]
                    assert rank(newctx,H)==rank(ctx,H)+direction
                    success+=1;break
                if u[0]==e:exit_count+=1;break
            else:raise AssertionError('macro failed to terminate')
print('navigation starts:',n,'successful leaf returns:',success,'boundary exits:',exit_count,'stuck:',stuck)
print('PASS: each successful NEXT/PREV leaf return changes decoded rank by exactly +/-1')
