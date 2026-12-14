// Enumerate Boolean equality templates modulo first occurrence renaming.
// Run: node boundary-representation-check.js
function check(n) {
  const m=n/3;
  let count=0,valid=0,maxHard=0;
  const covered=new Set();
  const hard=new Set(Array.from({length:2**n},(_,x)=>x).filter(x=>{
    for(let j=0;j<m;j++) if(![3,5,6].includes(x>>(3*j)&7))return false;
    return true;
  }));
  function rec(p,b) {
    if(p.length<n) {
      for(let t=-2;t<=b;t++) rec([...p,t],t===b?b+1:b);
      return;
    }
    count++;
    // -2 constant zero, -1 constant one, nonnegative indices variables
    const a=[];
    for(let x=0;x<2**b;x++){
      let z=0;
      for(let j=0;j<n;j++)
        if(p[j]===-1||(p[j]>=0&&(x>>p[j]&1))) z|=1<<j;
      a.push(z);
    }
    if(!a.every(x=>{
      for(let j=0;j<m;j++) if(![0,3,5,6].includes(x>>(3*j)&7))return false;
      return true;
    })) return;
    valid++;
    const hits=a.filter(x=>hard.has(x));
    maxHard=Math.max(maxHard,hits.length);
    for(const h of hits)covered.add(h);
  }
  rec([],0);
  if(maxHard!==1||covered.size!==3**m||hard.size!==3**m)
    throw Error("cover witness discrepancy");
  return {n,patterns:count,valid,maxHard,hard:hard.size,covered:covered.size};
}
console.log(JSON.stringify([check(3),check(6),check(9)]));
