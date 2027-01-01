const {chromium}=require("playwright"),assert=require("node:assert/strict");
const path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const browser=await chromium.launch({headless:true, executablePath:process.env.CHROME||(process.platform==="darwin"?"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome":undefined),args:["--disable-background-networking","--disable-sync","--no-first-run"]});
 try{
  for(const width of [1090,375]){
   const page=await browser.newPage({offline:true,viewport:{width,height:980}}),errors=[];
   page.on("pageerror",e=>errors.push(e.message));
   await page.goto(pathToFileURL(path.resolve(__dirname,"Lab.html")).href);
   if(process.argv[2])await page.screenshot({path:path.join(process.argv[2],"observer-"+width+".png"),fullPage:true});

   const data=require('node:fs').readFileSync(path.join(__dirname,'evidence','time.csv'),'utf8').trim().split('\n').map(l=>l.split(',').map(Number)).filter(([n,a,b,e,h])=>n===12&&a===b&&!h)
   const checks=await page.evaluate(cases=>{
     function check(x,id){if(!x)throw Error(id)}
     const fit=()=>check(document.documentElement.scrollWidth<=innerWidth,'overflow')
     let k=0;fit()
     for(let i of [0,1,2]){
       $('omit').children[i].click()
       check(document.querySelectorAll('.strip').length===2&&document.querySelectorAll('.strip .ok').length===0,'two')
       $('add').click()
       check(document.querySelectorAll('.strip .ok').length===1,'three');fit()
       for(const r of [6,10,15])for(const sign of [-1,1]){
         $('anchor').value=r;$('sign').value=sign;$('pick').click()
         check($('strategy').textContent.includes('기록이 '+(sign===1?'시계':'반시계')+' 방향'),'strategy');k++
       }
       $('reset').click();$('step').click();check($('tick').textContent==='t = 1','step')
       $('play').click();check(timer!==null,'timer');$('play').click();fit()
     }
     for(let i=0;i<4;i++){
       $('treat').children[i].click();let initial=seed.join('')
       $('after').click()
       check(i<2?!seed.some(Boolean):seed.join('')===initial,'seed');fit()
     }
     for(let [n,a,b,e,h,v] of cases){
       $('noise').children[e].click()
       check($('bars').children[a-1].lastChild.textContent===v+'틱','deadline')
       check($('bars').querySelector('.fast').firstChild.textContent===(e?'3칸':'4칸'),'best');fit()
     }
     return [k,cases.length]
   },data)
   assert.deepEqual(checks,[18,15]);assert.deepEqual(errors,[])
   console.log('PASS',width,'CSS px; offline; all 3 omissions, 18 adaptive choices, 4 seeds, 15 deadlines, playback controls')
   await page.close()
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
