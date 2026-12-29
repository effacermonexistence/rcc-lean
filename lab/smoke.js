const vm=require("node:vm"),assert=require("node:assert/strict"),fs=require("node:fs");
let buttons=[],inputs=[],nodes={};
const el=()=>({value:'0',textContent:'',hidden:false,classList:{toggle(){}},click(){this.onclick()},set innerHTML(x){
 this.html=x;
 if(this===nodes.sensors)inputs=[...x.matchAll(/<input aria-label=".*?" value="(.*?)"/g)].map(m=>({...el(),value:m[1]}));
 if(this===nodes.tabs)buttons=[...x.matchAll(/<button>(.*?)<\/button>/g)].map(m=>({...el(),textContent:m[1]}))
}});
const document={getElementById:id=>nodes[id]??=el(),querySelector:q=>nodes.tabs??=el(),querySelectorAll:q=>q==='.sensor input'?inputs:buttons};
class Worker{
 constructor(source){this.source=source}
 terminate(){}
 postMessage(data){vm.runInNewContext(this.source+';onmessage({data})',{data,postMessage:value=>this.onmessage({data:value})})}
}
let ctx={document,Worker,Blob:class{constructor(values){this.js=values.join('')}},URL:{createObjectURL:x=>x.js,revokeObjectURL(){}}};
vm.runInNewContext(fs.readFileSync('RCC-Control-Lab.html','utf8').split('<script>')[1].split('</script>')[0],ctx);
for(let [i,b] of [1,null,0,1,2,null].entries()){
 nodes.sample.value=i;nodes.sample.onchange();assert.equal(vm.runInNewContext('r.bits',ctx),b);buttons.forEach(v=>v.click());assert(nodes.body.html)
}
nodes.sample.value=0;nodes.sample.onchange();inputs[2].value=inputs[1].value;inputs[2].oninput();nodes.run.click();assert.equal(vm.runInNewContext('r.bits',ctx),null);
console.log("PASS embedded script with simulated DOM and worker; six examples, tabs, sensor edit and rerun")
