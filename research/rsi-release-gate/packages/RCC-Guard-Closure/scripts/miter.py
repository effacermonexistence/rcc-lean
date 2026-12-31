"""Re-elaborate unchanged RTL. Compare to the pinned synthesized JSON.
All matched initial states (8 or 3 flops per side); arbitrary 2-state inputs.
One transition has two state samples. This is a local step check, used inductively."""
from import_net import targets,ROOT,ck
from pathlib import Path
import os,subprocess as sp,shutil,sys,json
def wrapper(tri,flip,special):
    ports='input [4:0] authority,input cold,input [2:0] quiet' if tri else 'input [7:0] i'
    lead='.authority(authority),.cold(cold),.quiet(quiet)' if tri else '.i(i)'
    if special:
        ports+=' ,input cold';lead+=',.cold(cold)'
    original=f'''module compare(input clk,{ports},output aligned, output mismatch, output normal);
wire [7:0] a,b;
wire fa,fb,ka,kb;
spec one(.clk(clk),{lead},.state(a),.drive(fa),.drained(ka));
impl two(.clk(clk),{lead},.state(b),.drive(fb),.drained(kb));
assign aligned=(a==b);
assign mismatch=!aligned || (fa != {"!" if flip else ""}fb) || (ka!=kb);
assign normal=fa && fb;
endmodule
'''
    return original.replace('[7:0] a,b','[2:0] a,b').replace('.drained(','.rearm(') if special else original
def main(net,out):
    out.mkdir()
    (out/'rtl').mkdir()
    for p in ['guard.v','feedback.v','retained.v']:
        shutil.copyfile(ROOT/'rtl'/p,out/'rtl'/p)
    results={}
    for name,top,w in targets:
        for flip in [False,True]:
            k=name+('_mut' if flip else '')
            if not flip:shutil.copyfile(net/(name+'.json'),out/(name+'.json'))
            (out/(k+'.v')).write_text(wrapper(top=='triplet',flip,top in ('retained','firm')))
            front=f'''read_verilog rtl/guard.v rtl/feedback.v
chparam -set WAIT_TICKS {w} {top}
hierarchy -top {top}
proc
flatten
opt_clean
rename {top} spec
design -stash gold
read_json {name}.json
rename {top} impl
design -copy-from gold spec
read_verilog {k}.v
hierarchy -top compare
proc
flatten
opt_clean
check -assert
stat
sat -seq 2 -set-at 1 aligned 1 -set-at 1 normal 1 -show-outputs
sat -seq 2 -set-at 1 aligned 1 -prove mismatch 0 -show-inputs -show-outputs {"-falsify" if flip else "-verify"}
'''
            if top in ('retained','firm'):
                front=front.replace('rtl/guard.v rtl/feedback.v','rtl/retained.v').replace('chparam -set WAIT_TICKS 0 '+top,'')
            (out/(k+'.ys')).write_text(front)
            p=sp.run([os.getenv('YOSYS','yowasp-yosys'),'-Q','-T','-s',k+'.ys'],cwd=out,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=120)
            text=p.stdout.decode();(out/(k+'.log')).write_text(text)
            result='model found: FAIL!' if flip else 'no model found: SUCCESS!'
            ck(p.returncode==0 and result in text and 'SAT solving finished - model found' in text,(k,text[-900:]))
            results[k]=result;print(k,result,flush=True)
    (out/'summary.json').write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))
