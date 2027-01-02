const {chromium}=require("playwright"),assert=require("node:assert/strict");
const path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const browser=await chromium.launch({headless:true, executablePath:process.env.CHROME||(process.platform==="darwin"?"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome":undefined),args:["--disable-background-networking","--disable-sync","--no-first-run"]});
 try{
  for(const width of [1090,375]){
   const page=await browser.newPage({offline:true,viewport:{width,height:980}}),errors=[];
   page.on("pageerror",e=>errors.push(e.message));
   await page.goto(pathToFileURL(path.resolve(__dirname,"Lab.html")).href);
   const fs=require('fs'),data=i=>JSON.parse(fs.readFileSync(path.join(__dirname,'evidence',i+'.json'),'utf8'));
   assert.deepEqual(await page.evaluate(()=>rules),data('synthesis'))
   assert.deepEqual(await page.evaluate(()=>links),data('link'))
   const obs=await page.evaluate(()=>log)
   for(const [k,v] of Object.entries(data('spends'))){
     assert.equal(obs[k].count,v.pipe.length)
     assert.equal(obs[k].requests,v.request.script.length)
   }
   const checks=await page.evaluate(()=>{
     const ok=v=>{if(!v)throw Error('viewer contract')}
     for(const [i,c] of ['4회','상한 없음','상한 없음','4회'].entries()){
       $('choice').children[i].click();ok($('cap').textContent===c)
       for(let x of [0,64,128]){$('slider').value=x;model()
         if(i===1)ok($('model').textContent.includes((x+4)+'회'))
         ok(document.documentElement.scrollWidth<=innerWidth)
       }
     }
     ok($('events').children.length===7 && $('wires').children.length===5)
     $('slider').value=64;pick(1)
     return $('seq').textContent
   })
   assert.equal(checks,'0 → 0 → 3 → 4 → 6 → 10 → 18')
   assert.deepEqual(errors,[])
   console.log('Viewer PASS',width,'px | 4 menus, 3 note loads, 11 scripts, 5 endpoint cases')
   if(process.argv[2])await page.screenshot({path:path.join(process.argv[2],'cap-'+width+'.png'),fullPage:true})
   await page.close()
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
