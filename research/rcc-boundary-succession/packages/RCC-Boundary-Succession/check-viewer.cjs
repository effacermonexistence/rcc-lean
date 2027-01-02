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
   const demo=data('sessions');
   const grid=Array.from({length:12},()=>Array(16))
   for(const t of demo){
    const seq=Buffer.from(t.input,'hex'),a=Buffer.from(t.status,'hex'),b=t.pipe.split('.')
    let before=0;
    seq.forEach((v,j)=>{const r=[a[j],b[j]];if(grid[before][v])assert.deepEqual(grid[before][v],r);grid[before][v]=r;before=a[j]&15})
   }
   assert.deepEqual(await page.evaluate(()=>rows),grid)
   const metrics=await page.evaluate(()=>{
    let cells=0
    for(let s=0;s<12;s++)for(let i=0;i<16;i++){
     c=s;advance(i)
     if(c!==(rows[s][i][0]&15))throw Error('code')
     if(document.documentElement.scrollWidth>innerWidth)throw Error('overflow')
     cells++
    }
    $('demo').click();if(c!==5||$('trail').children.length!==3)throw Error('demo')
    $('round').click();if(c!==0)throw Error('turnover')
    $('veto').click();if(c!==3)throw Error('veto')
    $('fixed0').click();if($('pattern').textContent!=='A → B → 종료')throw Error('mode 0')
    $('fixed1').click();if($('pattern').textContent!=='A → 종료')throw Error('mode 1')
    $('mix').click();if(!$('pattern').textContent.endsWith('…'))throw Error('mix')
    $('demo').click()
    return cells
   })
   assert.deepEqual(errors,[]);assert.equal(metrics,192)
   console.log('Viewer PASS',width,'px | rows=192 | scenarios=3 | mixed obstruction and two controls')
   if(process.argv[2])await page.screenshot({path:path.join(process.argv[2],'succession-'+width+'.png'),fullPage:true})
   await page.close()
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
