"use strict";
function solve(m){
 const die=s=>{throw Error(s)}, obj=x=>x&&typeof x==="object"&&!Array.isArray(x);
 function fields(x,keys,path){if(!obj(x))die(path+" 객체 필요");for(const a of Object.keys(x))if(!keys.includes(a))die(path+" 알 수 없는 필드 "+a)}
 function label(x){if(typeof x!=="string"||!x.trim()||x.length>100)die("이름은 1~100자 문자열이어야 합니다.");return x}
 function list(x,n){if(!Array.isArray(x)||!x.length||x.length>n||new Set(x.map(label)).size!==x.length)die("중복 없는 이름 1~"+n+"개가 필요합니다.");return x}
 fields(m,["name","initial","states","commands","actions","rules"],"model");
 const name=label(m.name),C=list(m.commands,6),A=list(m.actions,10);
 if(!Array.isArray(m.states))die("states 배열 필요");
 const S=m.states,N=list(S.map(x=>x?.id),10),n=N.length,M=1<<n;
 for(const s of S){fields(s,["id","sensor","safe"],s.id);label(s.sensor);if(typeof s.safe!=="boolean")die(s.id+" safe 누락")}
 const bit=x=>{if(!N.includes(x))die("미등록 상태 "+x);return 1<<N.indexOf(x)};
 const init=list(m.initial,n).reduce((b,x)=>b|bit(x),0);
 const safe=S.reduce((b,s,i)=>s.safe?b|(1<<i):b,0);
 const names=b=>N.filter((_,i)=>b>>i&1);
 const T=new Map(),key=(x,c,a)=>JSON.stringify([x,c,a]);
 if(!Array.isArray(m.rules)||m.rules.length>600)die("rules 배열 필요 (최대 600행)");
 for(const r of m.rules){
  if(!Array.isArray(r)||r.length!==4)die("규칙은 [상태,명령,행동,결과목록] 형식입니다.");
  let [x,c,a,outs]=r;bit(x);
  if(!C.includes(c)||!A.includes(a)||!Array.isArray(outs)||outs.length>40)die("명령·행동 또는 결과목록 오류 "+key(x,c,a));
  let k=key(x,c,a);if(T.has(k))die("중복 규칙 "+k);
  for(let t of outs){if(!Array.isArray(t)||t.length!==3||typeof t[2]!=="boolean")die("결과는 [다음상태,공개관측,허용여부]");bit(t[0]);label(t[1])}
  T.set(k,outs)
 }
 const edges=S.map(s=>C.map(c=>A.map(a=>{let k=key(s.id,c,a);if(!T.has(k))die("규칙 누락 "+k+" · 불가능한 행동도 []로 명시하세요.");return T.get(k)})));
 const groups=[...new Set(S.map(s=>s.sensor))].map(v=>S.reduce((b,s,i)=>s.sensor===v?b|1<<i:b,0));
 const max=groups.length;
 let work=0;
 function game(k,first=false){
  let rank=new Int32Array(M).fill(-1),reason=new Int32Array(M).fill(-1);
  for(let b=1;b<M;b++)if(b&~safe)rank[b]=0;
  let round=1,cache;
  function check(b,c,ai){
   if(++work>5000000)die("계산 한도 초과 · 판정 보류. 상태나 행동을 줄여 주세요.");
   const post=new Map();
   for(let i=0;i<n;i++)if(b>>i&1){
    const out=edges[i][c][ai];
    if(!out.length)return {failure:"blocked",state:N[i]};
    for(const [y,o,ok] of out){
     if(!ok)return {failure:"forbidden",state:N[i],target:y,observation:o};
     post.set(o,(post.get(o)||0)|bit(y))
    }
   }
   for(const [o,y] of post)if(rank[y]>=0&&rank[y]<round)return {failure:"losing",observation:o,next:y};
   return {post:[...post]}
  }
  // Each message selects one action. The resulting belief depends on both message and public observation.
  function plan(b,c){
   if(!b)return [];
   const memo=cache[c];if(memo.has(b))return memo.get(b);
   let g=groups.map(x=>x&b).filter(Boolean),best=null;
   for(let mask=(1<<g.length)-1;mask>0;mask-=2){
    if(++work>5000000)die("계산 한도 초과 · 판정 보류");
    let part=0;for(let i=0;i<g.length;i++)if(mask>>i&1)part|=g[i];
    if(part!==b&&k===1)break;
    for(let ai=0;ai<A.length;ai++){
     let q=check(part,c,ai);if(q.failure)continue;
     let tail=plan(b^part,c);
     if(tail&&tail.length<k&&(!best||tail.length+1<best.length))best=[{part,action:A[ai],post:q.post},...tail];
     break
    }
    if(best?.length===1)break
   }
   memo.set(b,best);return best
  }
  while(rank[init]<0){
   cache=C.map(()=>new Map());let lost=[];
   for(let b=1;b<M;b++)if(rank[b]<0){
    for(let c=0;c<C.length;c++)if(!plan(b,c)){lost.push(b);reason[b]=c;break}
   }
   for(let b of lost)rank[b]=round;
   if(first||!lost.length)break;
   round++
  }
  if(first)return rank[init]<0;
  if(rank[init]>=0){
   // Finite losing certificate. Children have strictly smaller removal rank.
   let seen=new Set([init]),nodes=[];
   for(let b of seen){
    round=rank[b];let c=reason[b],node={id:b,states:names(b),rank:round,command:C[c]??null};nodes.push(node);
    if(!round){node.unsafe=names(b&~safe);continue}
    let gs=groups.map(x=>x&b).filter(Boolean);
    node.blocks=[];
    for(let mask=1;mask<(1<<gs.length);mask++){
     if(k===1&&mask!==(1<<gs.length)-1)continue;
     let part=0;for(let i=0;i<gs.length;i++)if(mask>>i&1)part|=gs[i];
     let tests=A.map((action,i)=>({action,...check(part,c,i)}));
     let good=tests.find(t=>t.post);
     if(good)node.blocks.push({part,valid:good.action});
     else{
      node.blocks.push({part,states:names(part),rejected:tests});
      if(gs.includes(part)&&k>1){node.blocks=[node.blocks.at(-1)];break}
     }
    }
    // Only the final blocks remain after singleton pruning.
    for(const block of node.blocks)
     for(const t of block.rejected || []) if(t.next)seen.add(t.next);
   }
   return {k,possible:false,nodes}
  }
  let seen=new Set([init]),policy=[];
  for(let b of seen)for(let c=0;c<C.length;c++){
   let signals=plan(b,c).map(({part,action,post},i)=>({i,states:names(part),sensor:[...new Set(S.filter((_,j)=>part>>j&1).map(x=>x.sensor))],action,
    next:post.map(([o,y])=>{seen.add(y);return {observation:o,id:y,states:names(y)}})}));
   policy.push({id:b,states:names(b),command:C[c],signals})
  }
  return {k,possible:true,policy}
 }
 let immediate=null,result,lower=null;
 for(let k=1;k<=max;k++){if(immediate===null&&game(k,true))immediate=k;result=game(k);if(result.possible)break;lower=result}
 const price=k=>k==null?null:Math.ceil(Math.log2(k));
 return {version:1,name,initial:init,states:n,sensors:max,firstK:immediate,firstBits:price(immediate),minK:result.possible?result.k:null,bits:result.possible?price(result.k):null,policy:result.policy||[],lower,work}
}
if(typeof module!=="undefined")module.exports=solve;
