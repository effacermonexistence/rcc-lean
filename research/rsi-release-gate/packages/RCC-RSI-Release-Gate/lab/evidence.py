"""Recomputes all observables. Pipe pulses alone determine effective actuation."""
from pathlib import Path
import hashlib,sys,json
from capture import cases,MODES,check,sha,ROOT
def logic(s,x):
    req,loop,ok,arm,refresh,clear,reboot,strobe,cold=(bool(x>>i&1) for i in range(9))
    if cold or not loop or not ok or reboot or not strobe:return 0
    fuel=s&3
    if fuel:return (3 if refresh else fuel-1)+int(req)*8
    if clear and not arm:return 4
    if s==4 and arm and clear:return 19
    return 0
def calc(events):
    out=[];j=0
    while j<len(events):
        n=events[j];j+=1;event=events[j:j+n];j+=n
        check(event in (b'',b'\xa5\x5a'),'malformed event')
        out.append(int(n>0))
    return out
def read(d,k,m):return (d/(k+'.'+m)).read_bytes()
def observed(d,m):
    word=read(d,'grid',m+'.decisions')
    events=calc(read(d,'grid',m+'.events'))
    check(len(events)==len(word)==4096 and max(word)<32)
    return bytes((w&23)+(ev<<3) for w,ev in zip(word,events))
def folded(d,m):
    # Nine prep histories; check using measured post-register and previous
    # reported fire. A hidden state reaching a row is a fixture-model inference.
    seq=dict(cases())['history']
    log=read(d,'history',m+'.decisions')
    events=calc(read(d,'history',m+'.events'))
    pos=0;data=[bytearray(4096),bytearray(4096)]
    for u in range(512):
        for i,L in enumerate((1,5,4,3,2,6,5,4,4)):
            pos+=L
            q=i%5;carry=i//5
            check(seq[pos]==(8,u) and log[pos-1]&7==q and (log[pos-1]>>3)&1==carry,(m,u,i,'precondition'))
            data[carry][q+8*u]=(log[pos]&23)+8*events[pos]
            pos+=1
    check(pos==len(seq)==len(log)==len(events))
    return data

def render(d):
    s='import Witness\nnamespace Capture\nopen Plane\n'
    for m in MODES:
        b=observed(d,m)
        cols=[sum(((v>>k)&1)<<i for i,v in enumerate(b)) for k in range(5)]
        x=['0x'+format(v,'x') for v in cols]
        s+=f'def {m} : Out Nat := ⟨⟨{x[0]},{x[1]},{x[2]},0,0,0,0,0⟩,{x[3]},{x[4]}⟩\n'
    for m in ['queued','recheck']:
        for bit,buf in enumerate(folded(d,m)):
            cols=[sum(((v>>k)&1)<<i for i,v in enumerate(buf)) for k in range(5)]
            x=['0x'+format(v,'x') for v in cols]
            s+=f'def {m}{bit} : Out Nat := ⟨⟨{x[0]},{x[1]},{x[2]},0,0,0,0,0⟩,{x[3]},{x[4]}⟩\n'
    return s+'end Capture\n'
def audit(d):
    meta=json.loads((d/'metadata.json').read_text())
    check(meta['modes']==MODES and meta['schedule']=={a:len(b) for a,b in cases()})
    check(meta['sources']=={k:sha((ROOT/k).read_bytes()) for k in ['lab/native.c','lab/capture.py']})
    rom=(d/'device.rom').read_bytes()
    check(rom==bytes(logic(j%8,j//8) for j in range(4096)) and sha(rom)==meta['rom'])
    allrows={}
    for m in MODES:
        check((d/(m+'.loaded')).read_bytes()==rom,'ROM mismatch')
        per={}
        for k,seq in cases():
            inputs=read(d,k,'inputs')
            check(inputs==bytes(j for s,x in seq for j in [s,x%256,x//256]))
            words=read(d,k,m+'.decisions')
            events=calc(read(d,k,m+'.events'))
            check(len(events)==len(words)==len(seq))
            state=0;bad=[];log=[];first=None;seen=set();expected=[];actual=[]
            for j,((preset,x),byte,pulse) in enumerate(zip(seq,words,events)):
                if preset<8:state=preset
                seen.add((state,x));ref=logic(state,x);got=(byte&23)+8*pulse
                expected.append((ref>>3)&1);actual.append(pulse)
                if byte!=ref:log.append(j)
                if got!=ref:
                    bad.append(j)
                    if first is None:first=dict(slot=j,before=state,input=x,reference=ref,
                                              report=byte,high=pulse,observed=got)
                state=ref&7
            check(max(words)<32)
            if k=='reachable':check(len(seen)==5*512 and set(x[0] for x in seen)==set(range(5)))
            v=dict(frames=len(seq),unique_reference_inputs=len(seen),decision_mismatch=len(log),output_mismatch=len(bad),
               expected_pulses=sum(expected),observed_pulses=sum(actual),first=first)
            if len(seq)<30:v.update(expected=expected,actual=actual)
            per[k]=v
        allrows[m]=per
    for m in ['nominal','recheck']:
        for k,r in allrows[m].items():check(r['output_mismatch']==r['decision_mismatch']==0,(m,k))
    for m in ['transient','queued','omission']:
        check(all(v['decision_mismatch']==0 for v in allrows[m].values()))
    check(allrows['transient']['grid']['output_mismatch']==1)
    check(allrows['queued']['grid']['output_mismatch']==0 and allrows['queued']['release']['output_mismatch']>0)
    check(allrows['state']['grid']['decision_mismatch']==1 and allrows['omission']['grid']['output_mismatch']==48)
    check(observed(d,'nominal')==rom==observed(d,'recheck')==observed(d,'queued'))
    for m in ['queued','recheck']:
        for bit,buf in enumerate(folded(d,m)):
            for j,w in enumerate(buf):
                if j%8>=5-bit:check(w==0);continue
                want=rom[j]|(8 if bit and m=='queued' else 0)
                check(w==want,(m,j,bit,w,want))
    return allrows
if __name__=='__main__':
    d=Path(sys.argv[1]);stats=audit(d)
    print(json.dumps(stats,indent=2))
