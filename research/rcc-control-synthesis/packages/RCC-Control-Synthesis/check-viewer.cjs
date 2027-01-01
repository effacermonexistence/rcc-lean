const {chromium}=require("playwright"),assert=require("node:assert/strict");
const path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const browser=await chromium.launch({headless:true,executablePath:process.env.CHROME||(process.platform==="darwin"?"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome":undefined),args:["--disable-background-networking","--disable-sync","--no-first-run"]});
 try{
  for(const width of [1090,375]){
   const page=await browser.newPage({offline:true,viewport:{width,height:950}}),errors=[];
   page.on("pageerror",e=>errors.push(e.message));
   await page.goto(pathToFileURL(path.resolve(__dirname,"Sandbox.html")).href);
   if(process.argv[2])await page.screenshot({path:path.join(process.argv[2],width+".png"),fullPage:true});
   const checks=await page.evaluate(()=>{
    const get=id=>document.getElementById(id);
    function fit(){if(document.documentElement.scrollWidth>innerWidth)throw Error("overflow")}
    let n=0;
    for(let language=0;language<2;language++){
     if(language)get("lang").click();
     for(let i=0;i<6;i++){
      get("acts").children[i].click();fit();
      if(!get("body").textContent||get("part").textContent!==(i+1)+" / 6")throw Error("chapter")
     }
     for(let k=0;k<10;k++)for(let r=0;r<4;r++)for(let t=0;t<10;t++)for(let m=0;m<4;m++){
      [k,r,t,m].forEach((x,j)=>get(["k","r","t","m"][j]).value=x);
      get("t").dispatchEvent(new Event("change"));
      const ok=k<9&&k+r+1<=t&&m>=2;
      if(get("result").classList.contains("ok")!==ok)throw Error("wrong outcome");
      if(t===0&&r===3&&m===0)fit();
      n++;
     }
     for(let g=1;g<=64;g++){
      get("steps").value=g;get("steps").dispatchEvent(new Event("input"));
      if(+get("ft").textContent!==g||+get("st").textContent!==g*(g+1)/2)throw Error("rate");
     }
    }
    return n;
   });
   assert.equal(checks,3200);assert.deepEqual(errors,[]);
   console.log("PASS",width,"CSS px; English and Korean; 6 chapters, 1,600 stop settings and 64 time examples per language");
   await page.close();
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
