const fs=require('node:fs'), solve=require('./engine.js');
try{
 const m=JSON.parse(fs.readFileSync(process.argv[2]||0,'utf8'));
 console.log(JSON.stringify(solve(m),null,2));
}catch(e){console.error(e.message);process.exitCode=1}
