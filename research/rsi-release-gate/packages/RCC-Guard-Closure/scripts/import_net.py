"""Narrow Yosys JSON -> Lean. Reject changes of clock, port order/width,
unexpected cell semantics, missing drivers, cycles or non-DFF state.
This extractor is part of the external trust boundary; never evaluates input code."""
from pathlib import Path
import sys,json,subprocess as sp,os,shutil,hashlib
def ck(x,msg='netlist invariant'):
    if not x:raise ValueError(msg)
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
ROOT=Path(__file__).resolve().parents[1]
targets=[('pair4','independent_guard',4),('pair5','independent_guard',5),('tri4','triplet',4),('tri5','triplet',5)]
targets.extend([('lock','retained',0),('firm','firm',0)])
def synth(out):
    out.mkdir(parents=True)
    (out/'rtl').mkdir()
    for f in ('guard.v','feedback.v','retained.v'):shutil.copyfile(ROOT/'rtl'/f,out/'rtl'/f)
    y=os.environ.get('YOSYS','yowasp-yosys')
    ver=sp.check_output([y,'-V'],text=True)
    (out/'version.txt').write_text(ver)
    for name,top,w in targets:
        cmd=f'read_verilog rtl/guard.v rtl/feedback.v; chparam -set WAIT_TICKS {w} {top}; synth -top {top} -flatten -noabc; check -assert; write_json {name}.json'
        if top in ('retained','firm'):
            cmd=f'read_verilog rtl/retained.v; synth -top {top} -flatten -noabc; dffunmap; simplemap; check -assert; write_json {name}.json'
        p=sp.run([y,'-Q','-T','-p',cmd],cwd=out,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=180)
        (out/(name+'.log')).write_bytes(p.stdout)
        ck(p.returncode==0,p.stdout[-300:])
def extract(f,name,top,w):
    src=json.loads(f.read_bytes())['modules']
    ck(list(src)==[top])
    m=src[top];ports=m['ports']
    triple=top=='triplet'
    lock=top in ('retained','firm')
    if not lock:ck(int(m['parameter_default_values']['WAIT_TICKS'],2)==w,'wait')
    inputs=dict(clk=1,authority=5,cold=1,quiet=3) if triple else dict(clk=1,i=8)
    if lock:inputs['cold']=1
    ack='rearm' if lock else 'drained'
    outputs={'state':3 if lock else 8,'drive':1,ack:1}
    ck(set(ports)==set(inputs)|set(outputs))
    for k,n in {**inputs,**outputs}.items():
        p=ports[k];ck(len(p['bits'])==n and not p.get('upto',0) and not p.get('offset',0))
        ck(p['direction']==('input' if k in inputs else 'output'))
    port=lambda k:ports[k]['bits']
    ctl=port('authority')+port('quiet')[:2]+port('cold') if triple else port('i')
    state=port('state');extra=port('quiet')[2:] if triple else (port('cold') if lock else [])
    keys=state+ctl+extra
    ck(len(set(keys+port('clk')))==len(keys)+1 and all(type(bit)==int for bit in keys))
    fields='mncdabeh'
    names=['r.'+x for x in fields[:len(state)]]+['i.'+x for x in fields]+(['x'] if extra else [])
    ck(len(keys)==len(names),'input mapping')
    env=dict(zip(keys,names));env.update({'0':'o.lo','1':'o.hi'})
    gates=[];regs={};items=[]
    for a in m['cells'].values():
        k=a['type'];c=a['connections']
        if k=='$scopeinfo':ck(not c);continue
        ck(all(len(b)==1 for b in c.values()),k)
        c={n:p[0] for n,p in c.items()}
        if k in ('$_DFF_P_','$_SDFF_PP0_','$_SDFFE_PP0P_'):
            ck(c['C']==port('clk')[0] and c['Q'] in state and c['Q'] not in regs)
            ck(set(c)==set({'$_DFF_P_':'CDQ','$_SDFF_PP0_':'CDQR','$_SDFFE_PP0P_':'CDQRE'}[k]))
            regs[c['Q']]=c
        else:items.append((k,c))
    ck(set(regs)==set(state))
    ops={'$_AND_':('land','AB'),'$_OR_':('lor','AB'),'$_NOT_':('inv','A'),'$_MUX_':('mux','SBA'),'$_XOR_':('xor','AB')}
    while items:
        rest=[]
        for k,c in items:
            ck(k in ops,k);op,order=ops[k]
            ck(set(c)==set(order+'Y'))
            if not all(c[j] in env for j in order):
                rest.append((k,c));continue
            b=c['Y'];ck(type(b)==int and b not in env and b!=port('clk')[0])
            gates.append('  let b%d := o.%s %s'%(b,op,' '.join(env[c[j]] for j in order)))
            env[b]='b%d'%b
        ck(len(rest)<len(items),'undriven/cyclic')
        items=rest
    nxt=[]
    for bit in state:
        r=regs[bit];v=env[r['D']]
        if 'E' in r:v='(o.mux %s %s %s)'%(env[r['E']],v,env[bit])
        if 'R' in r:v='(o.mux %s o.lo %s)'%(env[r['R']],v)
        nxt.append(v)
    five=str(w==5).lower();three=str(triple).lower()
    a='-- '+name+' : '+str(len(gates))+' gates; '+str(len(regs))+' positive-edge registers.\n'
    a+='def '+name+' : Circuit := fun o r i '+('x' if extra else '_x')+' =>\n'
    a+='\n'.join(gates)+'\n  ⟨⟨'+','.join(nxt+['o.lo']*(8-len(nxt)))+'⟩,'+env[port('drive')[0]]+','+env[port(ack)[0]]+'⟩\n'
    if lock:return a+('''theorem lockFaithful : Faithful lock := by
  intro r i e
  exact ⟨rfl,rfl⟩
theorem lockSweep : sweep lock = sweep keep := by
  decide +kernel
theorem lockOne : ∀ r i e, scalarRun lock r i e = scalarRun keep r i e :=
  reflect lockFaithful keepFaithful lockSweep
''').replace('lock',name).replace('keep', 'firmRef' if name=='firm' else 'keep')
    a+=f'''theorem {name}Faithful : Faithful {name} := by
  intro r i e
  exact ⟨rfl,rfl⟩
theorem {name}Sweep : sweep {name} = sweep (ref {five} {three}) := by
  decide +kernel
theorem {name}One : Matches {name} {five} {three} :=
  reflect {name}Faithful (refFaithful {five} {three}) {name}Sweep
'''
    return a
def generate(out):
    for f in ['guard.v','feedback.v','retained.v']:ck((out/'rtl'/f).read_bytes()==(ROOT/'rtl'/f).read_bytes())
    s='import Retain\nnamespace Plane\n\ndef Matches (c : Circuit) (w h : Bool) := ∀ r i e, scalarRun c r i e = scalarRun (ref w h) r i e\n'
    for name,top,w in targets:s+='\n'+extract(out/(name+'.json'),name,top,w)
    return s+'\nend Plane\n'
if __name__=='__main__':
    out=Path(sys.argv[1]).resolve()
    if not out.exists():synth(out)
    s=generate(out)
    print(s,end='')
