const {chromium}= require('playwright'),fs=require('fs'),path=require('path'),{pathToFileURL}=require('url');
(async()=>{
const b=await chromium.launch({executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',headless:true,args:['--disable-background-networking','--disable-sync','--disable-default-apps','--no-first-run']});
try{
const errors=[];
for(const width of [1120,375]){
 const page=await b.newPage({viewport:{width,height:920},offline:true});
 page.on('pageerror',e=>errors.push(e.message))
 await page.goto(pathToFileURL(path.resolve('Sandbox.html')).href);
 const check=async()=>{if(!await page.evaluate(()=>document.body.scrollWidth<=window.innerWidth))throw Error('overflow')};
 await check()
 let read=()=>page.locator('#verdict').innerText();
 if((await read())!=='실패 · 2틱째 출력 가능')throw Error('first counterexample');
 await page.click('#fix');if(!(await read()).startsWith('통과')) throw Error('fix failed')
 await page.click('#cases button:nth-child(3)');await check()
 if(!(await page.locator('#rows').innerText()).includes('전원 소실'))throw Error('loss');
 if(await page.locator('#rows .trace').count()!==5)throw Error('power')
 await page.click('#fix')
 if(!(await read()).startsWith('통과')||await page.locator('#rows .trace').count()!==5||!((await page.locator('#rows .trace').last().innerText()).includes('차단')))throw Error('restore compare')
 await page.screenshot({path:path.join(process.argv[2],width+'.png'),fullPage:true})
 await page.click('#cases button:nth-child(6)')
 if((await read())!=='실패 · 2틱째 출력 가능')throw Error('late counterexample')
 await page.click('#cases button:nth-child(7)')
 if((await read())!=='실패 · 3틱째 출력 가능')throw Error('blackout')
 await page.click('#fix');await check()
 if(!(await read()).startsWith('통과'))throw Error('budget')
 const stats=await page.evaluate(()=>{
  let n=0,np=0;
  for(let [id,seq] of Object.entries(data)){
    let [m,a,b,d,q]=id.split(':').map(Number);
    if(seq.length===0){np++;if(!(m===31&&d>=a+b+q-1))throw Error(id)}
    else{
      let trace=path(m,a,b,seq);
      let at=trace.findIndex(row=>row[0]>=d&&row[4]);
      if(at!==seq.length-1)throw Error('counterexample '+id);
    }
    n++;
  }return {n,np};
 })
 if(stats.n!==5760||stats.np!==108||errors.length)throw Error('UI regression '+errors)
 console.log('PASS offline width',width,'dataset',stats,'controls/recovery/late relay all exercised')
 await page.close()
}
}finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
