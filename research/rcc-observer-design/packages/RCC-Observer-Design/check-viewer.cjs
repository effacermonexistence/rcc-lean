const {chromium}=require("playwright"),assert=require("node:assert/strict");
const path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const browser=await chromium.launch({headless:true, executablePath:process.env.CHROME||(process.platform==="darwin"?"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome":undefined),args:["--disable-background-networking","--disable-sync","--no-first-run"]});
 try{
  for(const width of [1090,375]){
   const page=await browser.newPage({offline:true,viewport:{width,height:980}}),errors=[];
   page.on("pageerror",e=>errors.push(e.message));
   await page.goto(pathToFileURL(path.resolve(__dirname,"Lab.html")).href);
   if(process.argv[2])await page.screenshot({path:path.join(process.argv[2],"design-"+width+".png"),fullPage:true});

   const sample=require('./evidence/adversary.json').sample.sites.slice().sort((a,b)=>a-b)
   const result=await page.evaluate(sample=>{
    const ok=(v,id)=>{if(!v)throw Error(id)}
    const fit=()=>ok(document.documentElement.scrollWidth<=innerWidth,'width')
    ok(sample.join()==sites.join(),'site API')
    fit()
    ok($('steps').rows.length===6&&$('steps').rows[5].cells[1].textContent==='135'&&$('verdict').textContent.includes('정답'),'default')
    const counts={}
    for(const site of sample){
      const btn=document.querySelector('[data-i="'+site+'"]')
      btn.click()
      ok($('witness').textContent.includes(site+'번을 제외하면 보장 불가.'),'omitted')
      const q=[3,4,5].find(p=>2*site%p)
      ok(sites.filter(i=>i!==site&&2*i%q).length===3,'distance')
      fit()
    }
    $('restore').click()
    ok($('witness').textContent.includes('최소 4곳'),'reset')
    $('hole').value=3;$('hole').dispatchEvent(new Event('change'))
    $('lie').value=3;$('lie').dispatchEvent(new Event('change'))
    ok($('hole').value==='0','distinct damage')
    for(let p=3;p<=240;p++)if(!(240%p))
      for(const d of [-1,1])for(let x=0;x<=6;x++)for(let y=0;y<=6;y++)if(x!==y||!x){
        const {hist,sign}=simulate(p,d,x,y,p-1)
        ok(sign===d&&hist.length<=6&&new Set(hist.map(r=>r.i)).size===hist.length,'wrong direction '+[p,d,x,y])
        counts[hist.length]=(counts[hist.length]||0)+1
      }
    return counts
   },sample)
   assert.deepEqual(errors,[])
   console.log('PASS',width,'px; 12 deletion witnesses; adaptive tests by length',JSON.stringify(result))
   await page.close()
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
