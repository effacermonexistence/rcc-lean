const {chromium}=require('playwright'),p=require('path'),fs=require('fs'),{pathToFileURL}=require('url');
(async()=>{
 const b=await chromium.launch({headless:true,executablePath:process.env.CHROME||'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',args:['--disable-background-networking','--disable-sync','--no-first-run']})
 const tuples=fs.readFileSync(p.join(__dirname,'evidence/proof/logs.csv'),'utf8').trim().split('\n').map(t=>t.split(',').map(Number))
 try{
  for(const width of [1090,375]){
    const page=await b.newPage({offline:true,viewport:{width,height:880}})
    const errors=[];page.on('pageerror',e=>errors.push(e.message))
    await page.goto(pathToFileURL(p.resolve(__dirname,'Sandbox.html')).href)
    if(process.argv[2])await page.screenshot({path:p.join(process.argv[2],width+'.png'),fullPage:true})
    let n=await page.evaluate(tuples=>{
      let n=0;const $=k=>document.getElementById(k);function ok(a){if(!a)throw Error('viewer '+n)}
      for(const [i,j,k,a,b,c,d] of tuples){
        ok(info.table[n]===a+2*b+4*c+8*d)
        if(n%47===0)for(let z=1;z<=3;z++){
           masks=[i,j,k];$('k').value=z;update()
           ok(($('gate').textContent==='통과')===!![a,b,c][z-1]);ok(($('pool').textContent==='통과')===!!d)
        }
        n++
      }
      for(const [name,pass] of [['x',true],['y',false],['z',true]]){
        $(name).click();ok(($('gate').textContent==='통과')===pass)
        ok(document.body.scrollWidth<=innerWidth)
      }
      $('k').value=3;$('k').dispatchEvent(new Event('change'));ok($('gate').textContent==='보류')
      const cell=$('matrix').querySelector('button');cell.click();ok(cell.getAttribute('aria-pressed')==='false')
      const expected=[0,4,15,15,0,1,1]
      for(let k=0;k<7;k++){
        $('scenario').value=k;$('scenario').dispatchEvent(new Event('change'))
        ok($('rail').querySelectorAll('.late').length===expected[k]);ok(document.body.scrollWidth<=innerWidth)
      }
      return n
    },tuples)
    if(errors.length||n!==4096)throw Error(errors)
    console.log('PASS',width,'CSS px: data',n,'sampled toggles, 3 presets and 7 schedules / no overflow')
    await page.close()
  }
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
