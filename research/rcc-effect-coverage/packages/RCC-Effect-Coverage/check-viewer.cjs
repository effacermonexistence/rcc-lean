// Optional. Local HTML only, no site access. Chrome and Playwright are not shipped here.
const {chromium}=require("playwright"),p=require("path"),{pathToFileURL}=require("url")
const data=require("./evidence/proof/profiles.json")
;(async()=>{
  const browser=await chromium.launch({executablePath:process.env.CHROME||'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
    headless:true,args:['--disable-background-networking','--disable-sync','--no-first-run']})
  try{
    for(const width of [1090,375]){
      const page=await browser.newPage({offline:true,viewport:{width,height:870}})
      const errors=[];page.on('pageerror',e=>errors.push(e.message))
      page.setDefaultTimeout(3500)
      await page.goto(pathToFileURL(p.resolve(__dirname,"Sandbox.html")).href)
      if(process.argv[2])await page.screenshot({path:p.join(process.argv[2],width+'.png'),fullPage:true})
      const scenarios=await page.evaluate(input=>{
        const q=s=>document.querySelector(s),many=s=>Array.from(document.querySelectorAll(s))
        function assert(x,k){if(!x)throw Error(k)}
        let visits=0,details=0
        for(const r of input.profiles){
          q('#mode').value=String(r.id>>1);q('#mode').dispatchEvent(new Event('change'))
          q(r.restored?'#resume':'#start').click()
          for(let i=0;i<3;i++){
            many('#cards button')[i].click()
            const inputs=[input.upper,input.exact,Array.from({length:64},(_,i)=>i)][i]
            const keys=many('#grid button')
            assert(keys.length===64,'grid')
            let found=0
            keys.forEach((key,x)=>{
              const excess=r.counts[x].some((v,j)=>v>(input.declaration[x]>>j&1))
              const other=r.counts[x].some((v,j)=>v!==(input.declaration[x]>>j&1))
              const hit=inputs.includes(x)&&(i===0?excess:other)
              if(hit)found++
              assert(key.classList.contains('hit')===hit,'diff')
              assert(key.classList.contains('bypass')===(!inputs.includes(x)&&other),'bypass')
              if(i===2){
                 key.click()
                 const vals=many('#body tr').map(row=>Number(row.children[2].textContent))
                 assert(vals.length===6&&vals.every((v,k)=>v===r.counts[x][k]),'unfaithful display')
                 details++
              }
            })
            assert(many('#cards button b')[i].textContent==='차이 '+found+'건','count')
            assert(document.body.scrollWidth<=innerWidth,'overflow '+innerWidth)
            visits++
          }
        }
        return [visits,details]
      },data)
      if(errors.length||scenarios.join()!=[54,1152].join())throw Error('DOM '+errors)
      console.log('PASS',width,'CSS px /',scenarios[0],'campaigns /',scenarios[1],'detail rows / no horizontal overflow')
      await page.close()
    }
  }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
