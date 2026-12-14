// B4: finite exact tensor contraction checks in five semirings.
// Run: node semiring-witness-check.js
const rings=[
{name:"Boolean",z:0,o:1,a:(x,y)=>x||y,m:(x,y)=>x*y,v:[0,1]},
{name:"Nat",z:0,o:1,a:(x,y)=>x+y,m:(x,y)=>x*y,v:[0,1,2]},
{name:"Z",z:0,o:1,a:(x,y)=>x+y,m:(x,y)=>x*y,v:[-1,0,1]},
{name:"Z/4",z:0,o:1,a:(x,y)=>(x+y)%4,m:(x,y)=>(x*y)%4,v:[0,1,2,3]},
{name:"MinPlus",z:Infinity,o:0,a:Math.min,m:(x,y)=>x+y,v:[Infinity,0,1,2]}];
const edges=[[1,2],[3,4],[5,0]],ports=[0,1,2,3,4,5];
function rem(ps,es){return ps.filter(p=>!es.some(e=>e.includes(p)))}
function ind(x,ps,qs){return qs.reduce((s,p,i)=>s|(((x>>ps.indexOf(p))&1)<<i),0)}
function contract(r,arr,ps,es,ker){
  const outP=rem(ps,es),out=Array(2**outP.length).fill(r.z);
  for(let x=0;x<arr.length;x++){
    let w=arr[x];
    for(const e of es)w=r.m(w,ker[ind(x,ps,e)]);
    const y=ind(x,ps,outP);
    out[y]=r.a(out[y],w);
  }
  return [out,outP];
}
const results=[];
for(const r of rings){
  let count=0,zero=0;
  const v=r.v;
  const mats=Array.from({length:8},(_,i)=>
    Array.from({length:4},(_,j)=>v[(i+j*(i+1)+Math.floor(i/3))%v.length]));
  const kernels=[[r.o,r.z,r.z,r.o],[r.z,r.o,r.o,r.z],
    [r.o,r.o,r.o,r.o],[v[0],v[1],v[v.length-1],r.o]];
  for(const A of mats)for(const B of mats)for(const C of mats)for(const K of kernels){
    const t=Array.from({length:64},(_,x)=>r.m(r.m(A[x&3],B[x>>2&3]),C[x>>4&3]));
    for(let s=0;s<27;s++){
      const e1=[],e2=[];let q=s;
      for(const e of edges){
        const k=q%3;q=Math.floor(q/3);
        if(k===1)e1.push(e);if(k===2)e2.push(e);
      }
      const [d]=contract(r,t,ports,[...e1,...e2],K);
      const [u,p]=contract(r,t,ports,e1,K);
      const [v2]=contract(r,u,p,e2,K);
      if(d.length!==v2.length||d.some((x,i)=>x!==v2[i]))throw Error(r.name+" mismatch");
      count++;if(d.every(x=>x===r.z))zero++;
    }
  }
  results.push({semiring:r.name,comparisons:count,zeroResiduals:zero});
}
console.log(JSON.stringify(results));
