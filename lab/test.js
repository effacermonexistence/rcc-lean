const solve=require('./engine'),assert=require('node:assert/strict'),models=require('./examples');
// Independent exhaustive enumeration of encoders and decoders for small games.
function maps(n,k){if(!n)return [[]];return maps(n-1,k).flatMap(a=>Array.from({length:k},(_,i)=>a.concat(i)))}
function brute(m){
 const ids=m.states.map(x=>x.id),ss=[...new Set(m.states.map(x=>x.sensor))],ix=x=>ids.indexOf(x);
 const mask=xs=>xs.reduce((b,x)=>b|1<<ix(x),0);
 const safe=mask(m.states.filter(x=>x.safe).map(x=>x.id)),start=mask(m.initial);
 let first=null;
 for(let k=1;k<=ss.length;k++){
  const es=maps(ss.length,k),ds=maps(k,m.actions.length);
  let good=new Set(Array.from({length:1<<ids.length},(_,i)=>i).filter(b=>!(b&~safe))),old;
  let round=0;
  do{
   old=good;good=new Set([...old].filter(b=>m.commands.every(c=>es.some(e=>ds.some(d=>{
    const post={};
    for(let [i,x] of m.states.entries())if(b>>i&1){
     const msg=e[ss.indexOf(x.sensor)],a=m.actions[d[msg]],os=m.rules.find(t=>t[0]===x.id&&t[1]===c&&t[2]===a)[3];
     if(!os.length)return false;
     for(let [y,o,v] of os){if(!v)return false;let t=JSON.stringify([msg,o]);post[t]=(post[t]||0)|1<<ix(y)}
    }
    return Object.values(post).every(t=>old.has(t))
   })))));
   if(!round++&&first===null&&good.has(start))first=k
  }while(good.size!==old.size)
  if(good.has(start))return [first,k]
 }
 return [first,null]
}
function check(m){
 let r=solve(m);assert.deepEqual([r.firstK,r.minK],brute(m));
 for(let row of r.policy){
  let set=new Set();
  assert(row.signals.length<=r.minK);
  for(let sig of row.signals){
   for(let s of sig.sensor){assert(!set.has(s));set.add(s)}
   const tails=new Map();
   for(let x of sig.states){
    let os=m.rules.find(t=>t[0]===x&&t[1]===row.command&&t[2]===sig.action)[3];assert(os.length);
    for(let [y,o,ok] of os){assert(ok);let i=m.states.findIndex(q=>q.id===y);assert(m.states[i].safe);tails.set(o,(tails.get(o)||0)|1<<i)}
   }
   assert.equal(tails.size,sig.next.length);
   for(let v of sig.next){assert.equal(tails.get(v.observation),v.id);for(let c of m.commands)assert(r.policy.some(p=>p.id===v.id&&p.command===c))}
  }
  assert.deepEqual(row.signals.flatMap(s=>s.states).sort(),row.states.slice().sort())
 }
}
models.forEach(check);
let seed=817;const rand=n=>((seed=Math.imul(seed,1664525)+1013904223>>>0)>>>8)%n;
for(let i=0;i<1000;i++){
 let states=['A','B','C'].map(id=>({id,sensor:String(rand(3)),safe:rand(10)>0})),actions=['L','R'],commands=i%2?['go']:['go','halt'],rules=[];
 for(let {id} of states)for(let c of commands)for(let a of actions)rules.push([id,c,a,Array.from({length:rand(8)?1+rand(2):0},()=>[states[rand(3)].id,String(rand(2)),rand(6)>0])]);
 check({name:'test',states,initial:i%3?['A','B','C']:['A'],actions,commands,rules})
}
assert.throws(()=>solve({...models[0],rules:[]}));
console.log('PASS 6 examples, 1000 seeded games, policy replay and missing rule rejection')
