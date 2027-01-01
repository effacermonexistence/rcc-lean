const {chromium}=require("playwright"),assert=require("node:assert/strict");
const path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const browser=await chromium.launch({headless:true, executablePath:process.env.CHROME||(process.platform==="darwin"?"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome":undefined),args:["--disable-background-networking","--disable-sync","--no-first-run"]});
 try{
  for(const width of [1090,375]){
   const page=await browser.newPage({offline:true,viewport:{width,height:980}}),errors=[];
   page.on("pageerror",e=>errors.push(e.message));
   await page.goto(pathToFileURL(path.resolve(__dirname,"Lab.html")).href);
   if(process.argv[2])await page.screenshot({path:path.join(process.argv[2],"inverse-"+width+".png"),fullPage:true});
   const policies=require('./evidence/policies.json')
   const sets=Object.fromEntries(Object.keys(policies).map(k=>[k,require('./examples/'+k+'.json')]))
   const result=await page.evaluate(({policies,sets})=>{
     const ok=(x,s)=>{if(!x)throw Error(s)}
     const fit=()=>ok(document.documentElement.scrollWidth<=innerWidth,'layout')
     let checks=0
     for(const [name,{output:out}] of Object.entries(policies)){
       const d=sets[name];$('preset').value=name;$('preset').dispatchEvent(new Event('change'))
       ok(Object.keys(d).every(x=>JSON.stringify(d[x])===JSON.stringify(current[x])||x==='sensors'&&d.sensors.every((u,i)=>Object.keys(u).every(w=>JSON.stringify(u[w])===JSON.stringify(current.sensors[i][w])))),'preset')
       ok(!$('err').textContent&&model.F.length===out.minimal_supports.length,'count '+name)
       const sites=q=>model.index(q).map(i=>d.sensors[i].id)
       for(const [i,s] of model.F.entries())ok(JSON.stringify(sites(s))===JSON.stringify(out.minimal_supports[i].sites),'family')
       fit()
       if(!out.selected){ok(model.q===undefined,'blocked');continue}
       ok(sites(model.q).join()===out.selected.sites.join()&&model.cost(model.q)===out.selected.cost,'selection')
       function replay(node,ids,used,holes){
         const viable=ids.map((b,i)=>b<0?-1:i).filter(x=>x>=0)
         if(!viable.length)return
         if(node.leaf!==undefined){
           ok(viable.every(x=>d.actions[x].includes(node.leaf)),'leaf '+name);checks++;return
         }
         const i=d.sensors.findIndex(x=>x.id===node.id)
         ok(!used.includes(i)&&used.length<d.reads&&out.selected.sites.includes(node.id),'menu')
         const row=d.sensors[i].reports
         ok(node.arcs.length===new Set(row).size+1+(holes?1:0),'branch')
         for(const [a,f] of node.arcs){
           const lost=a==='미응답'
           replay(f(),ids.map((x,z)=>x-Number(!lost&&a!=='값 '+row[z])),used.concat(i),holes-Number(lost))
         }
       }
       replay(model.step(),Array(d.worlds.length).fill(d.lies),[],d.erasures)
     }
     choose(sets['equal-X'])
     $('answers').children[0].click();ok($('path').textContent.length>0,'path')
     $('again').click();ok(!$('path').textContent,'reset')
     $('raw').value=JSON.stringify(sets['equal-Y']);$('load').click()
     ok(model.q===undefined,'edit')
     $('reads').value=4;$('reads').dispatchEvent(new Event('input'));ok(!model,'stale')
     $('solve').click();ok(model.q===15,'deadline')
     ok(document.querySelectorAll('.edge').length===2,'frontier')
     fit()
     return checks
   },{policies,sets})
   assert(result>0);assert.deepEqual(errors,[])
   console.log('PASS',width,'px; 11 frontiers; valid terminal paths',result,'; JSON edit, reset, deadline, no overflow')
   await page.close()
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
