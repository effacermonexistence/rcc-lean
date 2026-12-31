const {chromium}=require('playwright'),p=require('path'),{pathToFileURL}=require('url');
(async()=>{
 const b=await chromium.launch({headless:true,executablePath:process.env.CHROME||'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',args:['--disable-background-networking','--disable-sync','--no-first-run']})
 try{
  for(const width of [1090,375]){
   const page=await b.newPage({offline:true,viewport:{width,height:920}})
   const errors=[];page.on('pageerror',e=>errors.push(e.message))
   await page.goto(pathToFileURL(p.resolve(__dirname,'Sandbox.html')).href)
   if(process.argv[2])await page.screenshot({path:p.join(process.argv[2],width+'.png'),fullPage:true})
   let result=await page.evaluate(()=>{
     const get=s=>document.getElementById(s)
     let n=0,k=0
     function ok(v,s){if(!v)throw Error(s+' '+n+' '+k)}
     for(let mode=0;mode<3;mode++)for(let q=0;q<=4;q++)for(let fault=0;fault<=1;fault++){
       get('required').value=q;get('fault').value=fault
       get('modes').children[mode].click()
       const can=(mode===1||q>=3?3:1)+fault >= (mode===2?q:3)
       ok((get('admit').textContent==='교체 허용')===can,'rule')
       ok((get('out').textContent==='잘못된 명령 통과')===(can&&q<=2),'output')
       ok(document.body.scrollWidth<=innerWidth,'layout')
       n++
     }
     for(let d=0;d<=6;d++)for(let s=0;s<=6;s++)for(let l=0;l<=2;l++)for(let r=0;r<=2;r++)for(let u=0;u<=2;u++)for(let v=0;v<=2;v++){
       ;[d,s,l,r,u,v].forEach((x,i)=>get('f'+i).value=x);update()
       ok(get('single').classList.contains('good')===(d>l+u),'single')
       ok(get('dual').classList.contains('good')===(s>l+r+v),'dual')
       ok(get('overall').classList.contains('good')===(d>l+u&&s>l+r+v),'combined')
       k++
     }
     return [n,k]
   })
   if(errors.length||result.toString()!=='30,3969')throw Error(errors)
   console.log('PASS',width,'CSS px; 30 changes and 3,969 two-cut decisions; no scenario overflow.')
   await page.close()
  }
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
