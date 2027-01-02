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
   const p=data('positive')
   assert.deepEqual(await page.evaluate(()=>lab),data('lab'))
   assert.deepEqual(await page.evaluate(()=>probes),data('probes'))
   const c=await page.evaluate(()=>stopCase)
   assert.equal(p.grants.slice(2*c.offset,2*c.offset+4),'020d')
   assert.deepEqual(p.pipe.split('.').slice(c.offset,c.offset+2),['',''])
   assert.equal(c.pipe,'..')
   const n=await page.evaluate(()=>{
    const truth=(v)=>{if(!v)throw Error('mismatch')}
    const click=(k,d,s)=>{$(k).click();truth($(d).textContent.includes(s))}
    click('open','log','1회');click('closed','log','0회')
    click('match','seen','1회');click('wait','seen','0회');click('veto','seen','0회')
    click('none','sets','없음');click('light','sets','충분')
    for(let i=1;i<=4;i++){
      $('r').value=i;size()
      const n=document.querySelectorAll('.same').length
      truth(i==4?n===0:n>0)
      truth(document.documentElement.scrollWidth<=innerWidth)
    }
    return $('states').children.length
   })
   assert.equal(n,12);assert.deepEqual(errors,[])
   console.log('Offline viewer PASS',width,'px | evidence + 7 controls + 4 diagnostic horizons')
   if(process.argv[2])await page.screenshot({path:path.join(process.argv[2],'hidden-'+width+'.png'),fullPage:true})
   await page.close()
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
