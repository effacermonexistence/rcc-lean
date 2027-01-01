const {chromium}=require("playwright"),assert=require("node:assert/strict");
const path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const browser=await chromium.launch({headless:true, executablePath:process.env.CHROME||(process.platform==="darwin"?"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome":undefined),args:["--disable-background-networking","--disable-sync","--no-first-run"]});
 try{
  for(const width of [1090,375]){
   const page=await browser.newPage({offline:true,viewport:{width,height:980}}),errors=[];
   page.on("pageerror",e=>errors.push(e.message));
   await page.goto(pathToFileURL(path.resolve(__dirname,"Lab.html")).href);
   if(process.argv[2])await page.screenshot({path:path.join(process.argv[2],"identity-"+width+".png"),fullPage:true});
   const checks=await page.evaluate(()=>{
     const get=id=>document.getElementById(id);
     let n=0;
     function fit(){if(document.documentElement.scrollWidth>innerWidth)throw Error("overflow")}
     for(let mask=0;mask<8;mask++)for(let q=0;q<2;q++){
       for(let j=0;j<3;j++)get("w"+j).checked=!!(mask&(1<<j));
       get("q"+q).click();fit();
       let c=q?5:3,ok=(mask&c)!==c;
       if(!get("title").textContent.includes(!mask?"선택":ok?"복원 가능":"복원 불가"))throw Error("selection");
       if(document.querySelectorAll(".light").length!==(ok?0:2))throw Error("highlight");n++;
     }
     get("reset").click();if(document.querySelectorAll("input:checked").length!==3)throw Error("reset")
     for(let r=1;r<=6;r++){
       let b=2,c=2;
       for(let d=0;d<=6;d++){
         get('r').value=r;get('d').value=d;get('d').dispatchEvent(new Event('change'));fit();
         if(+get("two").textContent!==b||+get("three").textContent!==c)throw Error("tally");
         b=d===0?r+1:b*r;c*=r;n++;
       }
     }
     return n;
   });
   assert.equal(checks,58);assert.deepEqual(errors,[]);
   console.log("PASS",width,"CSS px; offline; 16 history selections, reset, 42 bound comparisons");
   await page.close();
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
