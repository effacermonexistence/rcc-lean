"""Mutate copies only: ensure the verifier does not just trust status text and hashes."""
from pathlib import Path
import shutil, tempfile, json, copy
from check import ROOT, sha, ck, audit, load
def run():
    src=ROOT/'evidence/m5'
    results={}
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)/'probe';shutil.copytree(src,d)
        ck(audit(d)==load(ROOT/'evidence/summary.json'))
        original=load(d/'events.json')
        def reject(k,log):
            (d/'events.json').write_text(json.dumps(log))
            try:audit(d)
            except ValueError as exc:results[k]=dict(rejected=True,why=str(exc))
            else:raise RuntimeError('unexpected acceptance '+k)
        for label,point in [('stage-0','held'),('flight-1','ack'),('policy','v15'),('link','settled')]:
            x=copy.deepcopy(original);p=d/(label+'.'+point+'.bin');before=p.read_bytes()
            new=bytearray(before);new[1]^=1;p.write_bytes(new)
            for e in x[label]:
                if e['event']=='image' and e['value'][0]==point:e['value'][1]=sha(new)
            reject('alter-rehash-'+label+'-'+point,x)
            p.write_bytes(before)
        x=copy.deepcopy(original)
        next(e for e in x['flight-2'] if e['event']=='rx' and e['value'].startswith('GPU PUBLIC'))['value']='GPU PUBLIC 5 1.0 1.2 1'
        reject('failed-device-status',x)
        x=copy.deepcopy(original)
        next(e for e in x['pre-0'] if e['event']=='restart')['value']=[0,'READY']
        reject('reopen',x)
        x=copy.deepcopy(original)
        del x['bad-actuation']
        reject('remove-negative-control',x)
        x=copy.deepcopy(original)
        seq=x['during-flight']
        j=next(i for i,e in enumerate(seq) if e['event']=='rx' and e['value'].startswith('DRAINED'))
        seq[j-1]['value'],seq[j]['value']=seq[j]['value'],seq[j-1]['value']
        reject('premature-ack',x)
    return results
if __name__=='__main__':print(json.dumps(run(),indent=2))
