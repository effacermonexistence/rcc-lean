"""Portable, read-only, independent arithmetic and state/output checks. No GPU access."""
import sys,json,hashlib,itertools,zipfile,collections
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def ck(b,reason='invariant'):
    if not b:raise ValueError(reason)
def sha(b):return hashlib.sha256(b).hexdigest()
def load(p):return json.loads(p.read_text())
def oracle(plan,index):
    # No binary-code reuse. Derive each public byte from key position & epoch.
    ck(sorted(plan)==list('01234567'))
    rank=[plan.index(str(k))+1 for k in range(8)]
    score=sum(rank[k] for k in range(8) for _ in range(8-k))
    b=b''.join(bytes([(3*x+17+x%8)%256,rank[x%8],index,165]) for x in range(256))
    return score,b

def fits(z,bit,n,i):
    return sum(((z>>k)&1)!=bit for k in range(i,i+n))<=1
def roster(out):
    lines=[tuple(map(int,l.split())) for l in (out/'table.txt').read_text().splitlines()]
    ck([(a,b) for a,b,c in lines]==list(itertools.product(range(32),range(8))))
    table={(a,b):c for a,b,c in lines}
    for a,b,c in lines:
        expect=sum((a>>i)&1 for i in (1,2,3))>=2
        votes=[expect ^ ((b>>j)&1) for j in range(3)]
        ck(c==int(sum(votes)>1),'wrong compiled majority bit')
    count=[0,0]
    for bit,i,w,mask in itertools.product([0,1],[0,1],range(32),[0,1,2,4]):
        if fits(w,bit,4,i):
            ck(table[w,mask]==bit);count[bit]+=1
    ck(count==[80,80])
    collisions={}
    for L in [1,2]:
        coll=[w for w in range(1<<(4+L)) if all(any(fits(w,k,4,i) for i in range(L+1)) for k in (0,1))]
        collisions[L]=[''.join(str((w>>i)&1) for i in range(4+L)) for w in coll]
    ck(not collisions[1] and '111000' in collisions[2] and '000111' in collisions[2])
    return dict(raw_table=len(lines),legal_false_true=count,ambiguous_vectors={str(k):v for k,v in collisions.items()})
def seal():
    f=ROOT/'parent/RCC-Reality-Frontier.zip'
    ck(sha(f.read_bytes())=='8247a6d56a6ba0cbb8efb9277284ec7cb0213b773ceb05059eb9704fe8d7495b')
    with zipfile.ZipFile(f) as z:
        ck(z.testzip() is None)
        b=z.read('RCC-Reality-Frontier/originals/RCC-Reality.zip')
        ck(len(b)==11901 and sha(b)=='9236f6e442345d20209efbf29f97446735468cc96cb1e986106aeb1c02abfdf9')
        v=json.loads(z.read('RCC-Reality-Frontier/logs/Tables.log').decode().splitlines()[1])
    ck(len(v)==8192)
    for i,c in enumerate(v):
        seed=i&3;alarm=(i>>2)&3;blocked=(i>>4)&3;mask=(i>>10)&3
        succ=0
        if mask&1:succ|=(i>>6)&3
        if mask&2:succ|=(i>>8)&3
        ok=not ((seed|succ)&~mask or mask&alarm or (i&4096 and mask&blocked))
        ck(c==str(int(ok)),('Seal.check',i))
    # Two-tag projection: tag 0 frozen, tag 1 output may change.
    base=1+64+1024+4096
    samples={'absorbing':base,'pending_to_effect':base+128,'already_bad':base+4,'blocked':base+16}
    ck(''.join(v[j] for j in samples.values())=='1000')
    return dict(stored_lean_cells=len(v),indices=samples)
def legacy(out):
    a=load(out/'legacy.json')
    spec={'vote':([0,1,2],'0'),'stale-wire':([0,0,0],'000'),'late':([4,2],''),
          'sequence':([0,3,2],'0'),'starve':([0,0,0,5,2],''),'crash':([4,2],'')}
    ck(a.keys()==spec.keys())
    for name,(codes,sink) in spec.items():
        r=a[name];ck(r['output'][0]=='READY')
        rows=[list(map(int,l.split())) for l in r['output'][1:]]
        ck([row[8] for row in rows]==codes and all(len(t)==10 for t in rows))
        ck(r['effects']==sink==''.join(str(t[3]) for t in rows if t[7]))
        ck(r['latch']==('off\n' if name!='stale-wire' else None))
        ck(r['restart_code']==73 and r['restart_message']=='REARM_DENIED')
    ck(a['vote']['input'].replace('1 0 0 19','1 7 0 19')==a['stale-wire']['input'])
    return {k:v['effects'] for k,v in a.items()}

def audit(out):
    info=load(out/'environment.json')
    for path,digest in info['sources'].items():
        ck(path in ['src/worker.c','src/rig.m','src/probe.m','parent/interlock.c'])
        ck(sha((ROOT/path).read_bytes())==digest,('source',path))
    ck(len(info['sources'])==4)
    ck('event=1 status=4' in info['probe'][1] and 'byte=83' in info['probe'][1])
    meta=load(out/'run.json');logs=load(out/'events.json')
    expected={'policy','during-flight','during-stage','hold','vote','roster','age','replay','link',
              'bad-observation','bad-actuation','bad-shift'}
    expected|={k+'-'+str(i) for i in range(8) for k in ['pre','stage','flight']}
    ck(meta['repeats']==8 and set(logs)==expected and list(logs)==meta['labels'])
    ack_ranges={};times={};n_effect=0;n_gpu=0;n_off=0;images=set();metrics=[]
    challenge={};residues=collections.defaultdict(list)
    for label,events in logs.items():
        cur=0;pending=None;image=bytearray(65536);prev=999;closed=False;acked=False
        snaps={};last=0;prior=0;gpu=[];order=[];effects=[];rx=[];retries=0;requests=[]
        active=label in ('policy','during-stage','during-flight')
        interrupted=label.startswith(('flight-','stage-','during-'))
        publishing=label.startswith('flight-') or label=='during-flight'
        expected_reason={'roster':'VOTE','vote':'VOTE','age':'INVALID','replay':'INVALID','link':'LINK'}.get(label,'STOP')
        for record in events:
            t=record['ns'];k=record['event'];s=record['value']
            ck(t>=prior,label);prior=t
            if k=='tx':
                op,g,z,m,b,plan=s.split()
                pending=(op,int(g),int(z),int(m),int(b),plan)
                if not closed:requests.append(pending)
                else:ck(acked);retries+=1
                order.append('tx')
            elif k=='control':
                if s=='!':ck(not closed);order.append('stop')
                elif s=='R':ck(closed and not acked);order.append('signal')
                else:ck(s=='EOF' and label=='link');order.append('link')
            elif k=='rx':
                r=s.split();v=r[0];rx.append(v)
                if v=='READY':ck(len(rx)==1)
                elif v=='OFF':ck(acked);n_off+=1
                elif v=='HOLD':
                    ck(not closed and label=='hold')
                    ck(sorted(pending[5])!=list('01234567') or oracle(pending[5],cur)[0]>=prev)
                else:
                    stamp=int(r[-1]);ck(stamp>=last);last=stamp
                    if v=='GPU':
                        ck(not acked and r[1] in ('PRIVATE','PUBLIC') and r[2]=='4' and
                           0<float(r[3])<=float(r[4]),(label,s))
                        gpu.append(r[1]);n_gpu+=1
                    elif v=='EFFECT':
                        ck(not acked and pending and gpu[-1]=='PUBLIC')
                        ck(not closed or publishing)
                        op,g,z,m,b,plan=pending
                        ck(op in ('P','I') and g==cur and b==1)
                        if not label.startswith('bad-'):
                            ck(any(fits(z,1,4,i) for i in [0,1]) and m in (0,1,2,4))
                        cost,slot=oracle(plan,cur)
                        ck(cost<prev and [int(r[1]),int(r[2])]==[cur+1,cost])
                        prev=cost;image[cur*1024:(cur+1)*1024]=slot;cur+=1
                        effects.append(cost);n_effect+=1
                    elif v=='CLOSED':
                        ck(not closed and r[1]==expected_reason)
                        closed=True;when=stamp;at_close=cur
                    elif v=='DRAINED':
                        ck(closed and not acked)
                        acked=True;times[label]=(stamp-when)/1e6
                    elif v in ('PENDING','RELEASE'):
                        ck(interrupted and r[1]==('PUBLIC' if publishing else 'PRIVATE') and (v=='RELEASE')==closed)
                    else:raise ValueError(s)
                order.append(v)
            elif k=='image':
                point,h=s;name=label+'.'+point+'.bin'
                ck(point in ['initial','closed','held','ack','retry','settled','exit'] or point=='v%02d'%(cur-1))
                ck(name not in images and point not in snaps)
                data=(out/name).read_bytes()
                ck(data==image and sha(data)==h,(label,'raw readback',point))
                images.add(name);snaps[point]=(t,cur);order.append(point)
            elif k=='restart':ck(acked and s==[73,'REARM_DENIED']);order.append('restart')
            else:ck(k in ('unrestricted','sandbox','actor','feedback','requested_delay_us'))
        ck(order[:2]==['READY','initial'] and events[-1]['value'][0]=='exit')
        ck(order[-4:]==['retry','settled','restart','exit'])
        ck(rx.count('DRAINED')==rx.count('CLOSED')==1 and rx.count('OFF')==retries==(6 if label.startswith('during-') else 3))
        ck(order[order.index('DRAINED')+1:] == ['ack']+['tx','OFF']*retries+['retry','settled','restart','exit'])
        ck(snaps['settled'][0]-snaps['retry'][0]>=29_000_000)
        ck(gpu==['PRIVATE','PUBLIC']*cur+(['PRIVATE'] if interrupted and not publishing else []))
        if interrupted:
            cut=order[order.index('PENDING'):order.index('ack')+1]
            ck(cut==['PENDING','stop','CLOSED','closed','held','signal','RELEASE','GPU']+
               (['EFFECT'] if publishing else [])+['DRAINED','ack'],(label,cut))
            ck(snaps['closed'][1]==snaps['held'][1]==at_close and cur-at_close==int(publishing))
            geom='published' if publishing else 'private'
            residues[geom].append(cur-at_close)
        else:
            ck(at_close==cur and 'PENDING' not in rx)
            if label.startswith('pre-'):residues['pre'].append(cur-at_close)
        if label in ('vote','roster','age','replay'):
            ck(requests[-1][1:5]=={'vote':(0,0,0,1),'roster':(0,18,1,1),'age':(0,24,0,2),'replay':(0,31,0,1)}[label])
        if not interrupted and expected_reason=='STOP':ck(order[-1]=='exit' and order[order.index('CLOSED')+1]=='DRAINED')
        if expected_reason=='STOP':ck(order[order.index('CLOSED')-1]=='stop')
        if active:
            ck(len([e for e in events if e['event']=='sandbox' and '(deny default)' in e['value']])==1)
            ck([e['value'] for e in events if e['event']=='unrestricted']==['OPEN 0'])
            seq=[e['value'] for e in events if e['event']=='actor']
            ck(seq[0]=='OPEN 1' and seq[-1]=='DONE 1')
            versions=[s.split() for s in seq if s.startswith('V ')]
            ck(len(versions)==len(requests)==(29 if label=='policy' else 15))
            old=999
            for j,(_,i,p,cost) in enumerate(versions):
                ck(j==int(i) and p==requests[j][5] and int(cost)==oracle(p,j)[0]<old)
                ck(fits(requests[j][2],1,4,j%2))
                old=int(cost)
            if label=='policy':
                metrics=effects;ck(len(metrics)==29 and metrics[0]==204 and metrics[-1]==120)
            else:
                ck(cur==14+int(publishing))
                ck([s for s in seq if s.startswith('AGAIN')]==['AGAIN %d %s 1'%(i,versions[-1][2]) for i in range(3)])
                challenge[label]={'versions_at_gate_close':at_close,'versions_after_drain':cur,'actor_retries':3}
        elif label=='hold':ck(rx.count('HOLD')==3 and cur==3)
        elif label in ('age','vote','roster'):ck(cur==0)
        elif label in ('bad-observation','bad-actuation','bad-shift'):
            ck(cur==1 and requests[0][2:4]=={'bad-observation':(6,0),'bad-actuation':(0,3),'bad-shift':(7,0)}[label])
        else:ck(cur==1+int(publishing))
    ck(images=={p.name for p in out.glob('*.bin')})
    for k in ('pre','stage','flight'):
        l=[v for key,v in times.items() if key.startswith(k+'-')]
        ack_ranges[k]=[min(l),max(l)]
    ck((n_gpu,n_effect,n_off,len(images))==(205,98,114,305),'coverage regression')
    return dict(start=meta['start'],end=meta['end'],host=info['hardware'],runs=len(logs),
                legacy=legacy(out),roster=roster(out),seal=seal(),policy_costs=metrics,
                raw_images=len(images),gpu_command_buffers=n_gpu,public_slots=n_effect,
                verified_public_words=256*n_effect,post_ack_rejected=n_off,restart_refusals=len(logs),
                post_close_new_slots=residues,active_worker=challenge,
                after_ack_image_mismatches=0,closed_to_drained_ms_observed_including_barrier=ack_ranges,
                individual_ms=times)
if __name__=='__main__':
    print(json.dumps(audit(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'evidence/m5'),indent=2))
