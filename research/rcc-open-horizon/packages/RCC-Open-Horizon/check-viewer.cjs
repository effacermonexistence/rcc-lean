const {chromium}=require("playwright"),assert=require("node:assert/strict"),fs=require("node:fs");
const path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const browser=await chromium.launch({headless:true,executablePath:process.env.CHROME||(process.platform==="darwin"?"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome":undefined),args:["--disable-sync","--disable-background-networking","--no-first-run"]});
 try{
  const csv=name=>fs.readFileSync(path.join(__dirname,"evidence/proof",name+".csv"),"utf8").trim().split("\n").map(s=>s.split(",").map(Number));
  const input=csv("trials"),verdict=csv("verdicts");
  assert.equal(input.length,22680);
  for (const width of [1090,375]){
    const page=await browser.newPage({offline:true,viewport:{width,height:980}}),errors=[];
    page.on("pageerror",e=>errors.push(e.message));
    await page.goto(pathToFileURL(path.resolve(__dirname,"Sandbox.html")).href);
    if(process.argv[2])await page.screenshot({path:path.join(process.argv[2],width+".png"),fullPage:true});
    const out=await page.evaluate(()=>{
      const el=id=>document.getElementById(id);
      const result=[];
      for(const mode of ["extra","timeout","dark","tail"]){
        el(mode).click();
        if(document.documentElement.scrollWidth>innerWidth)throw Error("overflow");
        result.push(["panel","all","sum","health"].map(s=>el(s).textContent));
      }
      let selected=[];
      for(let i=0;i<7;i++)for(let j=0;j<2;j++){
        setValues([i,j,4,3,2,8,2]);
        if(document.documentElement.scrollWidth>innerWidth||el("events").children.length!==7)throw Error("display");
        selected.push(el("sum").textContent);
      }
      return [result,selected,table];
    });
    assert.deepEqual(out[0],[["일치","불일치","2회","안전 조건 위반"],["불일치","불일치","2회","안전 조건 위반"],["불일치","불일치","1회","검사 조건 충족"],["일치","일치","1회","검사 조건 충족"]]);
    assert.deepEqual(out[1],verdict.filter(x=>x.slice(2,7).join(",")==="4,3,2,8,2").map(x=>x[10]+"회"));
    assert.equal(out[2].length,22680*13);
    for(let i=0;i<22680;i++){
      const n=input[i].slice(0,7).reduce((k,x,j)=>k*[7,2,5,4,3,9,3][j]+x,0);
      assert.equal(i,n);
      assert.deepEqual(Array.from(out[2].slice(i*13,i*13+13),x=>parseInt(x,16)),input[i].slice(7).concat(verdict[i].slice(7)));
    }
    assert.deepEqual(errors,[]);
    console.log("PASS",width,"CSS px; 22,680 records decoded; 4 presets and 14 mode/queue combinations; no overflow.");
    await page.close();
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
