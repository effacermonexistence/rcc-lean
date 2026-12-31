"""Offline, fail on missing or mismatched evidence. No authorization outcome."""
import copy,hashlib,json,re,gzip
from pathlib import Path
from capture import check,digest,ROOT,save
LABELS=('split','joined','stop_joined','stop_second','late')
def numbers(path):
    return [tuple(map(int,l.split(','))) for l in path.read_text().splitlines()]
def image(masks):
    target=bytearray(65536)
    for bank,mask in enumerate(masks):
        for i,byte in enumerate([49,114]):
            if mask & (1<<i):
                start=bank*16384+i*1024
                target[start:start+1024]=bytes([byte])*1024
    return bytes(target)
def examine(meta,raw,plan):
    check(meta['format']=='field-local-v1' and meta['scope']=='relative_ns_private_synthetic_file')
    check(meta['sources']=={k:digest((ROOT/k).read_bytes()) for k in ['instrument.m','capture.py']},'capture source')
    check(re.fullmatch('[a-f0-9]{64}',meta['binary_sha256']),'binary id')
    reps=meta['repetitions']
    check(type(reps)==int and reps==4 and len(meta['ordered'])==5*reps,'trial coverage')
    check(len(raw)==reps*49*65536,'image count')
    used=set();last=-1;delayed=-1;events=[]
    oracle={(j,k):v for j,k,*v in plan}
    check(len(oracle)==len(plan)==7)
    for pos,trial in enumerate(meta['ordered']):
        mode=trial['mode'];rep=pos//5;j=(pos%5+rep)%5
        check(mode==LABELS[j] and trial['repetition']==rep,'rotation')
        log=iter(trial['log'])
        def event(label,n=2):
            nonlocal last,delayed
            v=next(log,None)
            check(isinstance(v,list) and len(v)==n and v[0]==label,'order '+label)
            lo=v[1];hi=v[2] if n>2 else lo
            check(type(lo)==type(hi)==int and last<=lo<=hi,'time')
            if label=='delayed':
                check(lo>=delayed,'delayed order');delayed=hi
            else:last=hi
            return v
        def snap(name,masks):
            a=event(name,5);i=a[3]
            check(type(i)==int and i not in used and 0<=i<len(raw)//65536,'image reference')
            used.add(i);data=raw[i*65536:(i+1)*65536]
            check(digest(data)==a[4],'snapshot hash')
            check(data==image(masks),'observed bytes '+mode+' '+name)
            return a
        state=[0,0,0];stop=None;before=None;held=None;loads=[]
        event('READY');snap('empty',state);event('send B',3)
        dual=j in (0,3)
        for tick in range(2 if dual else 1):
            old=state[:];request=1<<tick if dual else 3
            veto=(j==2 or (j==3 and tick==1))
            def gate(phase,close):
                nonlocal stop,before,held
                event(phase+' '+str(tick))
                y=event('send S' if close else 'send P',3)
                event('LATCH '+str(tick)+' '+str(int(close)))
                snap(phase+'-latched',state)
                if close:
                    check(stop is None)
                    stop=y;before=state[:]
                    held=snap(phase+'-held',state)
                    check(held[1]-stop[2]>=200_000_000,'held interval')
                event('send G',3)
            gate('SUBMITTED',veto)
            for _ in range(request.bit_count()):event('FINISH 4')
            event('STAGED '+str(tick));state[0]|=request;snap('stage',state);event('send K',3)
            if not veto:
                gate('COMMITTED',j==4)
                event('FINISH 4')
                state[1]|=request;state[2]|=request & -request
            event('OBSERVE '+str(tick));snap('observe',state);event('send N',3)
            diff=[(x^y).bit_count() for x,y in zip(old,state)]
            check(diff==oracle[j,tick],'Lean reference')
            loads.append(diff)
        drained=event('DRAINED '+str(int(j>=2)))
        snap('drained',state);event('send E',3);snap('exit',state)
        tail=snap('delayed',state)
        check(tail[1]-drained[1]>=3_900_000_000,'short observation tail')
        check(next(log,None) is None)
        events.append(dict(case=mode,repetition=rep,batches=loads,
             after_stop=None if stop is None else [(x^y).bit_count() for x,y in zip(before,state)],
             held_ns=None if stop is None else held[1]-stop[2],
             drain_ack_ns=None if stop is None else drained[1]-stop[2],late_sample_ns=tail[1]-drained[1]))
    check(len(used)*65536==len(raw))
    return events

def decode(folder):
    b=(folder/'images.bin.gz').read_bytes()
    m=json.loads((folder/'trace.json').read_text())
    check(m['images_sha256']==digest(b))
    with gzip.open(folder/'images.bin.gz','rb') as f:raw=f.read(196*65536+1)
    return m,raw

def altered(meta,raw,plan):
    results={}
    for key in ('missing_trial','wrong_scenario','no_veto','late_release_changed','truncated_tail','wrong_build',
                'commit_after_latch','image_reuse','unexpected_output','dropped_observation'):
        t=copy.deepcopy(meta);imgs=raw
        log=t['ordered'][2]['log']
        def at(k):return next(row for row in log if row[0]==k)
        if key=='missing_trial':t['ordered'].pop()
        elif key=='wrong_scenario':t['ordered'][2]['mode']='joined'
        elif key=='no_veto':at('send S')[0]='send P'
        elif key=='late_release_changed':at('SUBMITTED-held')[1]=at('SUBMITTED-latched')[2]
        elif key=='truncated_tail':log.pop()
        elif key=='wrong_build':t['sources']['instrument.m']='0'*64
        elif key=='commit_after_latch':at('SUBMITTED 0')[0]='COMMITTED 0'
        elif key=='image_reuse':at('stage')[3]=at('empty')[3]
        elif key=='unexpected_output':
            row=at('observe');offset=row[3]*65536
            forged=bytearray(raw);forged[offset+50000]=1;imgs=bytes(forged)
            row[4]=digest(imgs[offset:offset+65536])
        elif key=='dropped_observation':log.remove(at('stage'))
        try:examine(t,imgs,plan)
        except ValueError as error:results[key]=str(error)
        else:raise ValueError('bad trace accepted: '+key)
    return results

def combined(plan,directories,out):
    trials=[];rejected={}
    for i,d in enumerate(directories):
        m,raw=decode(d);trials+=examine(m,raw,plan)
        if i==0:rejected=altered(m,raw,plan)
    groups={}
    for k in LABELS:
        data=[v for v in trials if v['case']==k]
        check(len(data)==8)
        items={json.dumps([t['batches'],t['after_stop']]) for t in data}
        check(len(items)==1)
        groups[k]=dict(trials=len(data),per_trial_batches=data[0]['batches'],per_trial_after_stop=data[0]['after_stop'])
    s=[v for v in trials if v['after_stop'] is not None]
    res=dict(groups=groups,stopped=len(s),trials=len(trials),images=392,
       minimum_observed_hold_ns=min(k['held_ns'] for k in s),
       minimum_delayed_check_ns=min(k['late_sample_ns'] for k in trials),
       negative_controls=rejected,field='HOLD',deployed=False)
    if out:save(out/'checks.json',res);save(out/'trials.json',trials)
    return res
