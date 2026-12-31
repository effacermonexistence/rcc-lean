"""Host independent arithmetic against Metal history, ticket, actual files and phase ordering."""
from pathlib import Path
from netlist import check,load,sha,spec,synth_table,verify
import sys,struct,json
ROOT=Path(__file__).resolve().parents[1]
def cases():
    return {'normal':([118]*16,16),'stop':([116]*16,0),'pulse':([116]+[118,126,118]*5,0),
        'watchdog':([114]*16,0),'lost_lease':([102]*16,3),'actor_exit':([102]*16,3),
        'exit_still_renewed':([118]*16,16),'busy':([84]*16,0),
        'alternating':([118]*16,8),'late':([118]+[116]*15,1)}
def frame(d,k,events,W,vec,mask,ticket,exit_first):
    order=[x[1] for x in events]
    desired=['proposal','prior','submission','before',
             'actor_exit' if exit_first else 'repeat_proposal','sample','device','trace','after']
    if not exit_first:desired+=['actor_exit']
    check(order==desired,(k,'event order'))
    check(all(a[0]<=b[0] for a,b in zip(events,events[1:])))
    row={kind:value for _,kind,value in events}
    check(row['actor_exit']==0 and row['proposal']==mask and row['sample']==vec)
    if not exit_first:check(row['repeat_proposal']==mask)
    check(row['submission'].startswith('QUEUED '))
    for phase in ['prior','device']:
        tag,status,begin,end=row[phase].split()
        check(tag=='GPU' and status=='4' and 0<float(begin)<=float(end))
    check(float(row['prior'].split()[3])<=float(row['device'].split()[2]))
    def compare(which,buf):
        data=(d/(k+'.'+which+'.bin')).read_bytes()
        check(data==buf and row[which]==sha(data),(k,which,'file bytes'))
    # preamble: legitimized work exists, excluding a stuck-off implementation.
    expected=bytearray(65536);struct.pack_into('<I',expected,0,0x51000000)
    compare('before',expected)
    first=spec(14,119,W);token=spec(first&255,118+(mask&1),W)
    check(first==270)
    seq=[first,token];s=first&255;acks=[];hits=[];mismatch=[]
    for j,b in enumerate(vec):
        wire=b+((mask>>j)&1)
        y=spec(s,wire,W);seq.append((wire<<16)+y);s=y%256
        if y&512:acks.append(j+1)
        auth=token if ticket and j==0 else y
        if (auth^y)&256:mismatch.append(j+1)
        if auth&256:
            hits.append(j+1)
            struct.pack_into('<I',expected,4*(j+1),0x51000001+j)
    check(row['trace'].split()==['TRACE']+list(map(str,seq)),(k,'gpu state trajectory'))
    compare('after',expected)
    return dict(output_slots=hits,first_ack=acks[0] if acks else None,acks=acks,
                mismatch_with_current_vote=mismatch)
def readrun(e,base,slow,lag):
    file=load(e/'run.json');m=file['metadata'];rows=file['events'];summary={}
    sources=['src/agent.py','src/device.m','src/cut.metal','src/exercise.py']
    if lag:sources.append('src/lag.py')
    check(m['sources']=={p:sha((ROOT/p).read_bytes()) for p in sources},'source changed')
    if not lag:
        check(m['rom']==sha(base))
        for name,(vec,count) in cases().items():
            for ticket in [True,False]:
                k=name+('-ticket' if ticket else '-sample')
                x=frame(e,k,rows[k],4,vec,0xaaaa if name=='alternating' else 65535,ticket,
                        name in ['actor_exit','exit_still_renewed'])
                extra=ticket and name in ('watchdog','pulse','stop','busy')
                check(len(x['output_slots'])==count+int(extra))
                check(x['mismatch_with_current_vote']==([1] if extra else []))
                if name=='busy':check(not x['acks'])
                summary[k]=x
    else:
        check(m['rom4']==sha(base) and m['rom5']==sha(slow))
        for i in [0,1]:
            for z in [0,1]:
                for w in [4,5]:
                    k=f'lag{z}-w{w}-run{i}'
                    # Simulate the reference job on the assumed last admissible slot t3.
                    # 4 hidden samples beginning at t4, busy t8..9, then quiet.
                    vec=[102]*16;vec[7+z:9+z]=[6,6]
                    x=frame(e,k,rows[k],w,vec,65535,False,False)
                    check(x['output_slots']==[1,2,3])
                    x['ack_while_busy_model']=[j for j in x['acks'] if j in [8,9]]
                    check(x['ack_while_busy_model']==([8] if z==1 and w==4 else []))
                    check(x['first_ack']==(11 if z==0 else (8 if w==4 else 12)))
                    summary[k]=x
    check(set(rows)==set(summary))
    check(len(list(e.glob('*.bin')))-int(lag)==2*len(rows))
    return summary
def audit(folder):
    f=folder/'formal';d=folder/'delay'
    a,report=verify(f,ROOT/'rtl')
    check(a==(folder/'guard.bin').read_bytes())
    if (folder/'rtl-results.json').exists():check(report==load(folder/'rtl-results.json'))
    b,stats=synth_table(d,5)
    check(b==(d/'guard5.bin').read_bytes() and stats==load(d/'run.json')['metadata']['table'])
    check((d/'rtl/guard.v').read_bytes()==(ROOT/'rtl/guard.v').read_bytes())
    x=folder/'m5-first';y=folder/'m5-repeat'
    one=readrun(x,a,b,False);two=readrun(y,a,b,False);check(one==two,'repeat')
    for p in x.glob('*.bin'):check(p.read_bytes()==(y/p.name).read_bytes())
    three=readrun(d,a,b,True)
    for p in d.glob('*run0.*.bin'):check(p.read_bytes()==p.with_name(p.name.replace('run0','run1')).read_bytes())
    n=len(one)+len(two)+len(three)
    return dict(device_scenarios=n,device_commands=n*2,full_images=n*2,
        matched_image_pairs=n,matched_slot_transitions=n*16,paired_policy=one,delay=three)
if __name__=='__main__':
    print(json.dumps(audit(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'evidence'),indent=2))
