// Optional local-only regression, using a disposable browser context.
const {chromium}=require('playwright'),p=require('path'),{pathToFileURL}=require('url');
(async()=>{
const b=await chromium.launch({executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',headless:true,args:['--disable-background-networking','--disable-sync','--no-first-run']});
try{
for(const width of [1090,375]){
 const page=await b.newPage({offline:true,viewport:{width,height:870}});
 const errors=[];page.on('pageerror',e=>errors.push(e.message))
 await page.goto(pathToFileURL(p.resolve('Sandbox.html')).href);
 for(let j=0;j<5;j++){
   await page.click('#presets button:nth-child('+(j+1)+')');
   const status=await page.locator('#both').innerText();
   if(status!==(j===4?'통과':'거부'))throw Error('preset '+j);
   if(!await page.evaluate(()=>document.body.scrollWidth<=innerWidth))throw Error('layout overflow');
   if(j===0&&process.argv[2])await page.screenshot({path:p.join(process.argv[2],width+'.png'),fullPage:true});
 }
 await page.selectOption('#carry','31');
 if((await page.locator('#both').innerText())!=='거부')throw Error('restore carry');
 await page.click('#old2');
 if((await page.locator('#both').innerText())!=='통과')throw Error('clear carry');
 const result=await page.evaluate(()=>{
    let distinct=new Set(),miss=0,mixed=0;
    for(let a=0;a<32;a++)for(let n=0;n<32;n++)for(const c of cs)for(const r of rs){
       const [bits,ok]=lookup(a,n,c,r);
       if(ok!==Number((bits&224)===0))throw Error('mapping')
       distinct.add(idx(a,n,c,r));
       if(!ok&&lookup(0,n,c,r)[1]){miss++;if(lookup(a,0,c,r)[1])mixed++}
    }
    return [distinct.size,miss,mixed,get('before').textContent,get('after').textContent];
 });
 if(errors.length||JSON.stringify(result)!==JSON.stringify([86016,6012,2412,'총 11건 실행','총 8건 실행']))throw Error('viewer data '+errors)
 console.log('PASS',width,'CSS px · all cases and five presets ·',result.join(' / '));
 await page.close();
}
}finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
