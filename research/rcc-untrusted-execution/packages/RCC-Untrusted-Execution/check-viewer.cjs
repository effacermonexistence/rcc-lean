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
   assert.deepEqual(await page.evaluate(()=>traces),data('challenges'))
   const n=await page.evaluate(()=>{
    const ok=(v)=>{if(!v)throw Error('record or layout mismatch')}
    let observations=0
    traces.forEach((row,i)=>{
     pick(i)
     row.observed.forEach(([t,x,f],j)=>{
      $('phase').value=j;draw();observations++
      ok($('state').textContent===(f?'발생':'없음'))
      ok($('hit').textContent===pop(f)+' / '+row.edges.length)
      ok($('signals').children.length===row.n)
      ok(document.documentElement.scrollWidth<=innerWidth)
     })
    })
    for(let j=1;j<=8;j++){
     $('w').value=j;compute()
     ok(+$('r').textContent===(j+1)*(j*2+3))
    }
    for(let b of $('presets').children){b.click();ok(+$('case').value===+b.dataset.index)}
    pick(6);$('w').value=2;compute()
    return observations
   })
   assert.deepEqual(errors,[])
   console.log('Offline replay PASS',width,'px | 18 fault schedules |',n,'observations | 8 widths')
   if(process.argv[2])await page.screenshot({path:path.join(process.argv[2],'execution-'+width+'.png'),fullPage:true})
   await page.close()
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
