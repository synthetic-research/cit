// Relational boundary factorization: exhaustive Boolean triangle check.
// Run: node relational-boundary-check.js
const P=[0,1,2,3,4,5], E=[[1,2],[3,4],[5,0]];
function ok(bits,pair,mask){
  return (mask>>(((bits>>pair[0])&1)*2+((bits>>pair[1])&1)))&1;
}
function project(table,ports,keep){
  const out=new Set();
  for(const b of table){
    const k=keep.reduce((x,p,i)=>x|(((b>>ports.indexOf(p))&1)<<i),0);
    out.add(k);
  }
  return out;
}
function remaining(ports,edges){return ports.filter(p=>!edges.some(e=>e.includes(p)));}
let cases=0,nonempty=0;
for(let a=1;a<16;a++)for(let b=1;b<16;b++)for(let c=1;c<16;c++)
for(const linkMask of [9,6,15]){
  const base=Array.from({length:64},(_,i)=>i).filter(i=>
    ok(i,[0,1],a)&&ok(i,[2,3],b)&&ok(i,[4,5],c));
  for(let m=0;m<8;m++){
    const first=E.filter((_,i)=>m>>i&1),last=E.filter((_,i)=>!(m>>i&1));
    const keep=remaining(P,first);
    for(let n=0;n<(1<<last.length);n++){
      const second=last.filter((_,i)=>n>>i&1),out=remaining(keep,second);
      const direct=project(base.filter(i=>
        [...first,...second].every(e=>ok(i,e,linkMask))),P,out);
      const mid=project(base.filter(i=>first.every(e=>ok(i,e,linkMask))),P,keep);
      const staged=project([...mid].filter(i=>
        second.every(e=>ok(i,e.map(p=>keep.indexOf(p)),linkMask))),keep,out);
      if(direct.size!==staged.size||[...direct].some(i=>!staged.has(i)))
        throw Error(JSON.stringify({a,b,c,linkMask,first,second,direct:[...direct],staged:[...staged]}));
      cases++;if(direct.size)nonempty++;
    }
  }
}
console.log(JSON.stringify({cases,nonempty,failures:0}));
