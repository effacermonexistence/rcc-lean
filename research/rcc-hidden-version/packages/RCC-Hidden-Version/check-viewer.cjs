const {chromium}=require("playwright"),assert=require("node:assert/strict");
const p=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const browser=await chromium.launch({headless:true,executablePath:process.env.CHROME||(process.platform==="darwin"?"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome":undefined),args:["--disable-sync","--disable-background-networking","--no-first-run"]});
 try{
  for (const width of [1090,375]){
   const page=await browser.newPage({offline:true,viewport:{width,height:970}}),errors=[];
   page.on("pageerror",e=>errors.push(e.message));
   await page.goto(pathToFileURL(p.resolve(__dirname,"Sandbox.html")).href);
   if(process.argv[2])await page.screenshot({path:p.join(process.argv[2],width+".png"),fullPage:true});
   const result=await page.evaluate(()=>{
    const by=x=>document.getElementById(x);
    const fit=()=>{if(document.documentElement.scrollWidth>innerWidth)throw Error("width")};
    const values=Array.from(by("cases").children,b=>{b.click();fit();return ["i","j","ij"].map(k=>by(k).textContent).join("/")});
    for(let i=1;i<=40;i++){
      by("h").value=i;by("h").dispatchEvent(new Event("input"));fit();
      if(+by("need").textContent!==i*(i+1)||+by("states").textContent!==2*i+1||+by("bound").textContent!==(2*i+1)**2+1)throw Error("cut");
      if(document.querySelector(".both")||!by("answer").classList.contains("warn"))throw Error("early");
      by("end").click();fit();
      if(+document.querySelector(".both").textContent!==i*(i+1)||by("answer").classList.contains("warn"))throw Error("late");
    }
    return values;
   });
   assert.deepEqual(result,["1칸/1칸/불가능","3칸/3칸/5칸","3칸/3칸/3칸","3칸/2칸/6칸"]);
   assert.deepEqual(errors,[]);
   console.log("PASS",width,"CSS px; 4 roster examples and 40 cycle pairs tested before and at first separation. No overflow.");
   await page.close();
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
