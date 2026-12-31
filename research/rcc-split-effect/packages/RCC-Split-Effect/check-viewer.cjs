// Optional local test. Browser stays offline.
const {chromium}=require("playwright");
const assert=require("node:assert/strict");
const p=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const b=await chromium.launch({headless:true,executablePath:process.env.CHROME||(process.platform==="darwin"?"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome":undefined),args:["--disable-sync","--disable-background-networking","--no-first-run"]});
 try{
  for(const width of [1090,375]){
   const page=await b.newPage({offline:true,viewport:{width,height:950}}),err=[];
   page.on("pageerror",e=>err.push(e.message));
   await page.goto(pathToFileURL(p.resolve(__dirname,"Sandbox.html")).href);
   if(process.argv[2])await page.screenshot({path:p.join(process.argv[2],width+".png"),fullPage:true});
   let values=await page.evaluate(()=>{
    const get=id=>document.getElementById(id),seq=[];
    for(let m=0;m<8;m++){
     get("mode").selectedIndex=m;get("mode").dispatchEvent(new Event("change"));
     for(let i=0;i<4;i++){
      get("cuts").children[i].click();
      if(document.documentElement.scrollWidth>innerWidth||get("slots").childElementCount!==7)throw Error("layout");
      seq.push(parseInt(get("count").textContent));
     }
    }
    let n=0;
    for(let g=0;g<=12;g++)for(let j=0;j<=6;j++)for(let t=0;t<=16;t++){
     get("gain").value=g;get("drift").value=j;get("time").value=t;
     get("time").dispatchEvent(new Event("input"));
     const hi=g-j>j;
     if(get("possible").textContent!==(hi?(t>=9?"가능":"시간 부족"):"구별 불가"))throw Error("predicate");
     n++;
    }
    return [n,seq.join("")];
   });
   assert.deepEqual(values,[1547,"1221"+"1111"+"1111"+"1211"+"1222"+"2111"+"0111"+"0011"]);
   assert.deepEqual(err,[]);
   console.log("PASS",width,"CSS px; 32 interruption cases without overflow; 1,547 deadline and signal settings");
   await page.close();
  }
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
