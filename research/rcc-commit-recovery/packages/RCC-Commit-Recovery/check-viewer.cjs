// Optional UI test: run locally with Playwright and a Chromium executable.
const { chromium } = require("playwright");
const assert = require("node:assert/strict");
const { pathToFileURL } = require("node:url");
const p = require("node:path");
(async()=>{
 const mac="/Applications/Google Chrome.app/Contents/MacOS/Google Chrome";
 const browser=await chromium.launch({headless:true,executablePath:process.env.CHROME || (process.platform==="darwin"?mac:undefined),args:["--disable-background-networking","--disable-sync","--no-first-run"]});
 try {
   for (const width of [1090,375]) {
     const page=await browser.newPage({offline:true,viewport:{width,height:920}});
     const errors=[];
     page.on("pageerror",e=>errors.push(e.message));
     await page.goto(pathToFileURL(p.resolve(__dirname,"Sandbox.html")).href);
     if(process.argv[2]) await page.screenshot({path:p.join(process.argv[2],width+".png"),fullPage:true});
     const result=await page.evaluate(()=>{
       const elem=id=>document.getElementById(id);
       const read=(key,css)=>Array.from(elem(key).querySelectorAll(css),n=>n.textContent).join("|");
       const cycle=(id,f)=>Array.from(elem(id).children,button=>{
         button.click();
         if(document.documentElement.scrollWidth>innerWidth||button.getAttribute("aria-pressed")!=="true")throw Error("layout or focus");
         return f();
       });
       return [cycle("cut",()=>read("db","b")),cycle("policy",()=>elem("due").textContent),
          cycle("loss",()=>read("cost","td")),read("history","td")];
     });
     assert.deepEqual(result,[["1회|1회|1회","1회|2회|0회","1회|2회|0회","1회|1회|1회"],["B","A, B","A, B"],["불가|4|1|1|1","불가|불가|10|4|1"],"A, B|A|B|A|없음|A"]);
     assert.deepEqual(errors,[]);
     console.log("PASS",width,"CSS px; all 12 transaction cells, 3 ledger views, 10 label counts and both paths; no overflow.");
     await page.close();
   }
 } finally { await browser.close(); }
})().catch(e=>{console.error(e);process.exitCode=1});
