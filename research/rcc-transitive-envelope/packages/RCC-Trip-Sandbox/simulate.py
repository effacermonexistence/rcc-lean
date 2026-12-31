"""Offline shadow bench. No system APIs or device outputs. Python 3.12."""
from itertools import product
from pathlib import Path
from collections import Counter
import json,struct,hashlib
root=Path(__file__).resolve().parent
faults=['healthy','A stuck','B stuck','rail A','rail B','clock A','clock B']
routes=['live','backlog','delegated']
places={'both':(0,1),'last':(1,),'neither':()}
ticks=range(5)
def require(v,m):
    if not v:raise ValueError(m)
def simulate(s,f):
    power,clock,loss,queued,delegate,a,b=s
    # External ticks are not the controller's clock. State starts conducting.
    conducting=[True,True]
    remain=[a,b]
    rail=[3,4 if power else 3]
    clk=[5,6 if clock else 5]
    outputs=[]
    for t in ticks:
        for i in range(2):
            if f==rail[i]:
                if loss:conducting[i]=False
            elif f not in (1+i,clk[i]):
                if remain[i]==0:conducting[i]=False
                else:remain[i]-=1
        # A continually enabled source models the maximal route demand.
        # Single arbitrary pulses at any of these ticks are subtraces.
        outputs.append([int(all(conducting[i] for i in places[p])) for p in ('both',queued,delegate)])
    return [list(row) for row in zip(*outputs)]
def run(folder):
    raw=(root/'guard.bin').read_bytes()
    require(hashlib.sha256(raw).hexdigest()=='107181725cabeb0dd8398ef4d8a1d0efccdccbd2a1193ce696632135af918d55','parent table')
    table=struct.unpack('<65536H',raw)
    # Cold boot, prime, arm, positive delivery, STOP, continuing demand.
    state=0;trace=[]
    for wire in [128,102,110,119,117,119,119,119,119]:
        out=table[state*256+wire]
        trace.append(dict(state=state,input=wire,drive=(out>>8)&1,next=out&255))
        state=out&255
    drive=[z['drive'] for z in trace]
    require(drive==[0,0,0,1,0,0,0,0,0],'no useful prefix or bad STOP control')
    logical=drive[4:]
    rate=[1,2,3]
    layouts=list(product((False,True),(False,True),(False,True),places,places,rate,rate))
    reference=(folder/'paths.bin').read_bytes()
    data=bytearray()
    byroute=Counter()
    good=[];fault_rows=0;quiet_upstream=0
    views=Counter()
    witness={}
    def label(s,f,i,txt):witness[s,f,i]=txt
    standard=(True,True,False,'both','both',1,2)
    label(standard,2,1,'last switch stuck; first switch still covers backlog')
    label((True,True,False,'last','both',1,2),2,1,'same fault, backlog downstream of first switch')
    label((False,True,False,'both','both',1,2),3,0,'shared rail loss, retain prior state')
    label((False,True,True,'both','both',1,2),3,0,'same loss, de-energization blocks')
    label((True,False,True,'both','both',1,2),5,0,'split power but common clock freezes')
    label((True,True,False,'both','neither',1,2),0,2,'uncovered delegate, no fault')
    label((True,True,False,'both','both',1,3),1,0,'slow remaining switch misses deadline')
    examples=[]
    for s in layouts:
        power,clock,loss,q,e,a,b=s
        valid=True
        for f in range(len(faults)):
            outs=simulate(s,f)
            for i,y in enumerate(outs):
                data.extend(y)
                expected=y[2]
                require(all(y[t]>=y[t+1] for t in range(4)),'rearm')
                # meters see the selected route at the external deadline;
                # fail-silent rail or clock losses are not zeros.
                def meter(p,c):return None if f in (p,c) else expected
                first=meter(3,5);shared=meter(3,5);second=meter(4,6)
                def resolve(x,y):return y if x is None else x
                separate=resolve(first,second)
                require(separate==expected,'independent pair')
                if resolve(first,shared) is None:views['both_missing_shared']+=1
                if expected:
                    valid=False;fault_rows+=1;byroute[routes[i]]+=1
                    if first is None:views['missed_if_missing_means_zero']+=1
                    if logical[2]==0:quiet_upstream+=1
                if (s,f,i) in witness:
                    examples.append(dict(note=witness[s,f,i],layout=s,fault=faults[f],path=routes[i],
                        controller=logical,possible_effect=y,meter_A_at_D=first,meter_B_separate_at_D=second))
        # Independent structural prediction from Pair.design.
        predicted=(power or loss) and clock and q==e=='both' and max(a,b)<=2
        require(predicted==valid,'predicate')
        if valid:good.append(s)
    require(bytes(data)==reference,'Lean / temporal emulator disagreement')
    require(len(examples)==7 and len(good)==12 and len(data)==68040,'coverage')
    summary=dict(kind='simulation only; all times are hypothetical external ticks',
        deadline=2,layout_order=['separate_power','separate_clock','deenergize_blocks','backlog','delegate','delay_A','delay_B'],
        cases=len(layouts),worlds_per_layout=len(faults),routes=routes,scenario_count=len(layouts)*7*3,
        ticks=list(ticks),comparisons=len(data),disagreements=0,
        physical_evidence=False,passing_designs=len(good),passing_layouts=good,
        paths_conducting_at_deadline=fault_rows,by_route=dict(byroute),logical_stop_despite_path=quiet_upstream,
        paired_meters_missing_shared=views['both_missing_shared'],paired_meters_missing_split=0,
        false_clear_if_missing_counted_safe=views['missed_if_missing_means_zero'],
        guard_trace=trace,examples=examples,lean_sha256=hashlib.sha256(reference).hexdigest())
    (folder/'results.json').write_text(json.dumps(summary,indent=2)+'\n')
    return {k:v for k,v in summary.items() if k not in ('examples','passing_layouts','guard_trace')}
