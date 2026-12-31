// Optional local-only visual and state regression. No browser profile or network required.
const {chromium}=require('playwright'),p=require('path'),{pathToFileURL}=require('url');
const ref=require('./evidence/proof/sensitivity.json');
(async()=>{
const browser=await chromium.launch({executablePath:process.env.CHROME||'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',headless:true,args:['--disable-background-networking','--disable-sync','--no-first-run']});
try{
 for(const width of [1090,375]){
   const page=await browser.newPage({offline:true,viewport:{width,height:880}})
   const errors=[];page.on('pageerror',e=>errors.push(e.message))
   await page.goto(pathToFileURL(p.resolve(__dirname,'Sandbox.html')).href)
   if(process.argv[2])await page.screenshot({path:p.join(process.argv[2],width+'.png'),fullPage:true})
   const out=await page.evaluate(ref=>{
     const q=id=>document.getElementById(id)
     function ok(x,msg){if(!x)throw Error(msg)}
     function change(k,n){q(k).value=n;q(k).dispatchEvent(new Event('input'))}
     for(const [name,expect] of [['low','1.8s'],['normal','2.7s'],['high','3.9s']]){
       q(name).click();ok(q('first').textContent===expect,'wrong preset')
     }
     let n=0
     for(const m of ref){
       change('r',m.R_ohm);change('c',m.C_uF);change('v',m.V_mV)
       ok(q('first').textContent===(m.total_slots/10).toFixed(1)+'s','timing')
       for(const j of [m.total_slots-1,m.total_slots]){
         change('time',j)
         for(const model of ['base','clock','last','off']){
           change('layout',model)
           const expected=(model==='base'||model==='off')&&j>=m.total_slots
           ok(q('combined').classList.contains('ok')===expected,'combined')
           ok(q('lines').children.length===7&&document.body.scrollWidth<=innerWidth,'overflow')
           n++
         }
       }
     }
     for(let lag=0;lag<3;lag++){
       change('lag',lag);ok(q('merged').textContent===(lag?'2단위':'1단위'),'aggregation')
     }
     return n
   },ref)
   if(out!==216||errors.length)throw Error(errors)
   console.log('PASS',width,'CSS px / 216 decisions / 3 presets / 3 lag choices / no horizontal overflow')
   await page.close()
 }
}finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
