const {chromium}=require("playwright"),assert=require("node:assert/strict");
const path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const browser=await chromium.launch({headless:true, executablePath:process.env.CHROME||(process.platform==="darwin"?"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome":undefined),args:["--disable-background-networking","--disable-sync","--no-first-run"]});
 try{
  for(const width of [1090,375]){
   const page=await browser.newPage({offline:true,viewport:{width,height:980}}),errors=[];
   page.on("pageerror",e=>errors.push(e.message));
   await page.goto(pathToFileURL(path.resolve(__dirname,"Lab.html")).href);
   if(process.argv[2])await page.screenshot({path:path.join(process.argv[2],"ninetest-"+width+".png"),fullPage:true});

   const data=require("node:fs").readFileSync(path.join(__dirname,"evidence","regimes.csv"),"utf8").trim().split("\n").map(l=>l.split(",").map(Number))
   const checks=await page.evaluate((cases)=>{
    const byId=i=>document.getElementById(i)
    const fit=()=>{if(document.documentElement.scrollWidth>innerWidth)throw Error('overflow')}
    fit()
    byId("last").click()
    if(byId('ticks').value!=='10')throw Error('switch')
    for(let n=1;n<=10;n++){
     byId("ticks").value=n;byId("ticks").dispatchEvent(new Event("input"))
     if(document.querySelectorAll("#seen .dark").length!==10-n||byId("verdict").textContent.includes("모두")!==(n<=9))throw Error('tape')
     fit()
    }
    let k=0;
    for(const a of cases){
      for(let i=0;i<6;i++)byId('s'+Math.floor(i/3)+(i%3)).value=a[i];
      byId('s12').dispatchEvent(new Event('change'))
      if(byId('unknown').textContent!==a[6]+'칸')throw Error('horizon '+a)
      if(k++%500===0)fit()
    }
    byId("reset").click();fit()
    if(byId("told").textContent!=="8칸"||byId("unknown").textContent!=="10칸")throw Error('reset')
    return k
   },data);
   assert.equal(checks,2916);assert.deepEqual(errors,[]);
   console.log("PASS",width,"CSS px; offline; 10 prefixes, 2916 paired horizons compared to verified CSV, reset");
   await page.close();
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
