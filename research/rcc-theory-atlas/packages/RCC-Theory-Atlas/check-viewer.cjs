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

    function set(id,i){get(id).value=i;get(id).dispatchEvent(new Event('change'))}
    let n=0
    for(let j=0;j<9;j++){
      get('route').children[j].click();fit();
      for(let id of ['text','law','question'])if(!get(id).textContent)throw Error("empty");
    }
    for(let j=2;j<=18;j++){
     set("time",j);
     if(!["pos","neg"].every(id=>get(id).textContent===String(BigInt(j)**BigInt(2*j))))throw Error("alias");
     fit()
    }
    for(let j=0;j<7;j++){
     set('tick',j)
     if(+get('count').textContent!==2*4**j||+get('syn').textContent!==2*2**j||+get('opp').textContent!==0)throw Error('ensemble')
    }
    for(let k=1;k<=6;k++){
     get("modes").children[k-1].click();
     let x=2,y=3;const points=document.querySelector('polyline').points;
     if(points.length!==49)throw Error('size');
     for(let j=0;j<49;j++){
      const v=points.getItem(j),norm=Math.sqrt((x*x+y*y)/13)
      if(Math.abs(v.y-(124-28*Math.log2(norm)))>.001||v.y<5||v.y>213||v.x!==44+9*j)throw Error("plot "+j+" "+v.y);
      if(j===48&&get("gain").textContent!==norm.toFixed(3)+" ×")throw Error("ratio")
      ;[x,y]=Math.floor(j/k)%2===0?[(2*x+3*y)/4,(x+2*y)/4]:[(2*x+y)/4,(3*x+2*y)/4]
     }
     for(let r=0;r<=6;r++)for(let t=0;t<=12;t++){
       set('delay',r);set('deadline',t)
       for(const [id,v] of [['shared',r+k],['priority',r+1]]){
         if(get(id).dataset.pass!==String(k>=3&&t>=v))throw Error('price')
         n++
       }
       if(t===0||t===r+1||t===r+k)fit()
     }
    }
    return n
   });
   assert.equal(checks,1092);assert.deepEqual(errors,[]);
   console.log("PASS",width,"CSS px; 9 theory tabs, 294 chart points, 1092 stop checks, 17 dual-law pairs and 7 phase ensembles");
   await page.close();
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
