"""Additional RTL: a fresh and a one-tick-delayed observation may disagree."""
from pathlib import Path
import os,sys,shutil,subprocess as sp,json
from netlist import check,decode,spec,sha
ROOT=Path(__file__).resolve().parents[1]
CASES=[('quorum',0,5,'proof'),('too_soon',0,4,'unsafe_ack'),('pair_blocks',1,4,'missed'),('useful',0,5,'useful')]
def main(out):
    os.umask(0o077);out.mkdir(0o700);(out/'rtl').mkdir()
    for p in ('guard.v','feedback.v'):shutil.copyfile(ROOT/'rtl'/p,out/'rtl'/p)
    for name,pair,delay,test in CASES:
        cmd='read_verilog rtl/guard.v rtl/feedback.v; '
        cmd+=f'chparam -set PAIR {pair} -set WAIT_TICKS {delay} feedback_challenge; prep -top feedback_challenge -flatten; check -assert; '
        if test=='proof':cmd+='sat -seq 1 -tempinduct -maxsteps 25 -prove bad 0 -verify'
        else:cmd+=f'sat -seq 14 -set-at 14 {test} 1 -show-inputs -show-outputs -dump_json {name}.json'
        cp=sp.run([os.getenv('YOSYS','yowasp-yosys'),'-Q','-T','-p',cmd],cwd=out,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=100)
        (out/(name+'.log')).write_bytes(cp.stdout)
        check(cp.returncode==0,(name,cp.stdout[-350:]))
        print(name,flush=True)
    print(audit(out))
def audit(out):
    for f in ('guard.v','feedback.v'):check((ROOT/'rtl'/f).read_bytes()==(out/'rtl'/f).read_bytes())
    results={}
    for name,pair,delay,test in CASES:
        s=(out/(name+'.log')).read_text()
        if test=='proof':
            check('Induction step proven: SUCCESS!' in s and '-prove bad 0 -verify' in s)
            results[name]='inductive';continue
        check('SAT solving finished - model found' in s)
        # Decode all 14 steps, independent of the temporal proof.
        rows=[{} for _ in range(14)]
        for line in s.splitlines():
            a=line.split()
            if len(a)==5 and a[0].isdigit() and a[1].startswith('\\') and a[2].isdigit():
                rows[int(a[0])-1][a[1][1:]]=int(a[2])
        state=rows[0]['state'];live=prev=pending=clear=0;seen=confirmed=False
        for j,r in enumerate(rows):
            q=[1-live,1-live,1-prev]
            if r['fault']:q[r['fault']-1]=r['lie']
            check(r['quiet']==sum(v<<i for i,v in enumerate(q)))
            bits=q[0]+2*q[1] if pair else (3 if sum(q)>=2 else 0)
            step=spec(state,((j==0)<<7)|(bits<<5)|r['authority'],delay)
            ack=step>>9;go=(step>>8)&1
            check([r[k] for k in ('state','drive','drained','pending_out','live_out')]==[state,go,ack,pending,live])
            retired=j>0 and state%4==3
            check(r['unsafe_ack']==int((confirmed or ack) and bool(pending or live or go)))
            check(r['missed']==int(clear>=5 and not(pending or live) and retired and not ack))
            check(r['useful']==int(seen and ack and r['fault']==1 and not r['lie']))
            clear=clear+1 if retired and not(live or pending) else 0
            confirmed=confirmed or ack;seen=seen or (go and r['spawn'])
            prev,live=live,(pending&1) or (r['keep'] and live)
            pending=(pending>>1)+8*(go and r['spawn']);state=step%256
        check(rows[-1][test]==1)
        results[name]={k:rows[-1][k] for k in ('quiet','drained','live_out','pending_out',test)}
    return results
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
