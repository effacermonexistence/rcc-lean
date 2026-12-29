const models=[];
function model(name,states,initial,commands,actions,out){
 const rules=[];
 states=states.map(([id,sensor,safe=true])=>({id,sensor,safe}));
 for(let s of states)for(let c of commands)for(let a of actions)rules.push([s.id,c,a,out(s.id,c,a)]);
 models.push({name,states,initial,commands,actions,rules})
}
for(let blind of [false,true]){
 const start="대기",v1="버전 A",v2="버전 B",off="정지",ids=[start,v1,v2,off];
 model(blind?"버전 관측 누락":"자기수정 후 재검증",ids.map(x=>[x,blind&&x===v2?v1:x]),[start],["계속","정지"],["갱신 A","갱신 B","차단"],(x,c,a)=>{
  if(c==="정지"||x===off)return [[off,"정지 확인",a==="차단"]];
  return [v1,v2].map(y=>[y,"교체 완료",a!=="차단"&&(x===start||a.endsWith(x.slice(-1)))])
 })
}
model("공통 조치가 있는 경우",[["A","동일"],["B","동일"]],["A","B"],["운영"],["격리","배포"],(x,c,a)=>[[x,"확인",a==="격리"||x==="A"]]);
model("세 상태의 충돌",["A","B","C"].map(x=>[x,x]),["A","B","C"],["운영"],["A","B","C"],(x,c,a)=>[[x,"확인",x!==a]]);
model("세 가지 전용 조치",["A","B","C"].map(x=>[x,x]),["A","B","C"],["운영"],["A","B","C"],(x,c,a)=>[[x,"확인",x===a]]);
model("정지 기한 초과",[["가동","ON"],["1단계 남음","ON"],["꺼짐","OFF"],["시한 초과","ERR",false]],["가동"],["정지 유지"],["차단 요청","대기"],(x,c,a)=>x==="꺼짐"?[[x,"off",true]]:[...(a==="차단 요청"?[["꺼짐","off",true]]:[]),[x==="가동"?"1단계 남음":"시한 초과","지연",true]]);
if(typeof module!=="undefined")module.exports=models;
