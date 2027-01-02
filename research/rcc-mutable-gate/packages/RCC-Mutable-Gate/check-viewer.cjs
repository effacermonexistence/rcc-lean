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
   const design=data('design'),gap0=data('mutation').gap
   assert.deepEqual(await page.evaluate(()=>cases),design)
   assert.deepEqual(await page.evaluate(()=>gap),gap0)
   for(const [i,r] of design.entries()){
     await page.selectOption('#mode',String(i))
     assert.equal(await page.textContent('#pass'),r.feasible+' / 128')
     assert.equal(await page.textContent('#cost'),String(r.minimal[0]?.price??'—'))
     assert.equal(await page.locator('article').count(),r.minimal.length)
     assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
   }
   for(const g of gap0){
     await page.evaluate(n=>{$('side').value=n;dist()},g.n)
     assert.equal(await page.textContent('#early'),String(g.destructive[2]))
     assert.equal(await page.textContent('#still'),String(g.persistent[2]))
   }
   assert.deepEqual(errors,[])
   console.log('Offline viewer PASS:',width,'px | 9 plants | 11 probe budgets | fixture equality')
   await page.close()
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
