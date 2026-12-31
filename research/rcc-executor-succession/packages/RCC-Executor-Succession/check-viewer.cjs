const {chromium}=require('playwright'),p=require('path'),fs=require('fs'),{pathToFileURL}=require('url');
(async()=>{
 const b=await chromium.launch({headless:true,executablePath:process.env.CHROME||'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',args:['--disable-background-networking','--disable-sync','--no-first-run']})
 const pairs=fs.readFileSync(p.join(__dirname,'evidence/proof/pairs.csv'),'utf8').trim().split('\n').filter(x=>x.startsWith('2,1,')).map(t=>t.split(',').map(Number))
 try{
  for(const width of [1090,375]){
    const page=await b.newPage({offline:true,viewport:{width,height:900}})
    const errors=[];page.on('pageerror',e=>errors.push(e.message))
    await page.goto(pathToFileURL(p.resolve(__dirname,'Sandbox.html')).href)
    if(process.argv[2])await page.screenshot({path:p.join(process.argv[2],width+'.png'),fullPage:true})
    let n=await page.evaluate(pairs=>{
      const $=id=>document.getElementById(id)
      let n=0
      function ok(x,k){if(!x)throw Error(k+' '+n)}
      const status=id=>$(id).classList.contains('ok')
      for(let i=0;i<7;i++){
        $('modes').children[i].click()
        ok($('modes').children[i].getAttribute('aria-pressed')==='true','preset')
        ok(document.body.scrollWidth<=innerWidth,'layout')
      }
      for(const [,,x,y,a,b,c,,race,d] of pairs){
        setPair(x,y)
        ok(status('alone')===!!a&&status('delay')===!!d&&status('exact')===!!(a&&b),'handoff')
        ok(status('overlap')===!race&&status('common')===!!c,'coexistence')
        ok($('path').textContent.length&&!$('path').textContent.includes('undefined'),'trace')
        n++
      }
      return n
    },pairs)
    if(errors.length||n!==1024)throw Error(errors)
    console.log('PASS',width,'CSS px:',n,'decisions; 7 presets; no preset overflow')
    await page.close()
  }
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
