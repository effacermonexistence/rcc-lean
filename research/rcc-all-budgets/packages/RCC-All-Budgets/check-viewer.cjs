const {chromium}=require("playwright"),assert=require("node:assert/strict");
const path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const browser=await chromium.launch({headless:true, executablePath:process.env.CHROME||(process.platform==="darwin"?"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome":undefined),args:["--disable-background-networking","--disable-sync","--no-first-run"]});
 try{
  for(const width of [1090,375]){
   const page=await browser.newPage({offline:true,viewport:{width,height:980}}),errors=[];
   page.on("pageerror",e=>errors.push(e.message));
   await page.goto(pathToFileURL(path.resolve(__dirname,"Lab.html")).href);
   if(process.argv[2])await page.screenshot({path:path.join(process.argv[2],"all-budgets-"+width+".png"),fullPage:true});
   const grid=require("fs").readFileSync(path.join(__dirname,'evidence','ring27.csv'),'utf8').trim().split('\n').map(a=>a.split(',').map(Number))
   const outcome=await page.evaluate(grid=>{
    const ck=(e,msg)=>{if(!e)throw Error(msg)}
    let checked=0,steps=0
    for(const [j,k,Q] of grid){
      $('b').value=j;$('h').value=k;$('m').value=12;reset()
      ck((price(j,k).q||0)===Q,'price')
      if(Q===0){ck($('step').disabled,'false acceptance');continue}
      for(const [i,r] of worst[j+','+k]){
        const c=now()
        ck(!c.leaf&&c.choices[0]===i&&!(r===null&&c.g>=k),'wrong query')
        hist.push([i,r]);steps++
      }
      let eq=now()
      ck(['보류','승인'].includes(eq.leaf)&&hist.length===Q,'terminal')
      ck(eq.p.every(i=>(i<3)===(eq.leaf==='보류')),'decision')
      reset();$('step').click()
      ck($('trail').textContent.length>0&&$('next').textContent===eq.leaf,'path')
      ck(document.documentElement.scrollWidth<=innerWidth,'overflow')
      $('reset').click();ck(hist.length===0,'reset')
      checked++
    }
    $('b').value=3;$('h').value=1;$('m').value=9;reset()
    ck($('best').textContent.includes('부족'),'under')
    $('m').value=10;$('m').dispatchEvent(new Event('change'))
    ck($('best').textContent.includes('충족'),'exact')
    $('opts').lastElementChild.click()
    ck(hist[0][1]===null&&$('opts').lastElementChild.disabled,'erasure')
    $('version').selectedIndex=1;scope();ck($('scope').textContent.includes('반대'),'version')
    $('version').selectedIndex=0;$('veto').selectedIndex=1;scope();ck($('scope').textContent.includes('무시'),'veto')
    return [grid.length,checked,steps]
   },grid)
   assert.deepEqual(errors,[]);assert.equal(outcome[0],90);assert.equal(outcome[1],20)
   console.log('PASS',width,'CSS px; 90 thresholds, 20 worst traces,',outcome[2],'reads; reset, erasure, version, veto, fit')
   await page.close()
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
