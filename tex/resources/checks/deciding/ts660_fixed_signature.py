from ts660_s25 import *
from ts660_phase_audit import compatible
from math import ceil,log2

A0='a'; LEFT=(A0,(A0,A0)); RIGHT=((A0,A0),A0); CT=(A0,A0)
def constants(t):
    if isinstance(t,V):return set()
    if isinstance(t,tuple):return constants(t[0])|constants(t[1])
    return {t}
class Code:
    def __init__(self,alphabet):
        alphabet=sorted(alphabet);self.fallback=alphabet[0]
        bits=(len(alphabet)-1).bit_length();self.enc={}
        for i,c in enumerate(alphabet):
            code=A0
            for j in range(bits):code=((RIGHT if i>>j&1 else LEFT),code)
            self.enc[c]=(CT,code)
        self.inv={v:k for k,v in self.enc.items()}
        assert len(self.inv)==len(alphabet) and len(set(map(size,self.inv)))==1
    def encode(self,t):
        if isinstance(t,V):return t
        if isinstance(t,tuple):return (A0,(self.encode(t[0]),self.encode(t[1])))
        return self.enc[t]
    def decode(self,t):
        if isinstance(t,tuple) and t[0]==A0 and isinstance(t[1],tuple):
            return tuple(map(self.decode,t[1]))
        return self.inv.get(t,self.fallback)

def main():
    r=Random(66030);rules_checked=guards_checked=equations=matches=simsteps=0
    for h in (1,2):
        for n in range(4):
            tr={}
            for q,a in product(('s','q'),A):
                if r.random()<.8:tr[q,a]=(r.choice(('s','q','A','R')),r.choice(A),r.choice((-1,0,1)))
            w=r.choice(('','0','1','01'));m=Machine(h,3,tr,w)
            rules=[p for rs in m.rules.values() for p in rs];alpha=set().union(*(constants(a)|constants(b) for a,b in rules));alpha|=constants(m.canonical());c=Code(alpha)
            def target(d):
                if not d or r.random()<.45:return A0
                if r.random()<.25:return r.choice(tuple(c.inv))
                return target(d-1),target(d-1)
            for a,b in rules:
                ea,eb=c.encode(a),c.encode(b);u,v=list(vars_at(ea)),list(vars_at(eb));assert dict(u)==dict(v) and len(u)<=3 and size(ea)==size(eb)
                assert dict(u)=={x:2*d for x,d in vars_at(a)};rules_checked+=1
                for _ in range(5):
                    e={x:target(5) for x,_ in u};f={x:c.decode(t) for x,t in e.items()}
                    for p,ep in ((a,ea),(b,eb)):
                        assert c.decode(inst(ep,e))==inst(p,f);equations+=1
                    got={};assert match(ea,inst(ea,e),got) and got==e;matches+=1
            for rs in m.rules.values():
                for i,(a,b) in enumerate(rs):
                    for p,q in rs[:i]:assert not compatible(c.encode(a),c.encode(p));guards_checked+=1
            t=m.canonical();seen=set()
            while t is not None and t not in seen and len(seen)<50:
                seen.add(t);et=c.encode(t);assert c.decode(et)==t
                got=[]
                for a,b in m.rules.get(t[0],[]):
                    e={};ea,eb=c.encode(a),c.encode(b)
                    if match(ea,et,e):got.append(inst(eb,e))
                nxt=m.step(t);assert got==([] if nxt is None else [c.encode(nxt)]);simsteps+=1;t=nxt
    print(f'8 compilers; {rules_checked} rules; {guards_checked} guard checks; {equations} decoding equations; {matches} arbitrary-substitution matches; {simsteps} canonical simulation steps; PASS')
if __name__=='__main__':main()
