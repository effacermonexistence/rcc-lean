"""Check an offline cross-host receipt. Metadata is self-reported, not attestation."""
from pathlib import Path
import json,zipfile,io,sys,collections,hashlib
from interlock import sha,check,canon
from stimuli import csv
root=Path(__file__).resolve().parent
def readz(p,keys):
    check(p.is_file() and p.stat().st_size<4_000_000,'receipt length')
    with zipfile.ZipFile(p) as a:
        check(len(a.namelist())==len(keys) and set(a.namelist())==keys,'receipt members')
        check(all(i.file_size<2_000_000 for i in a.infolist()),'member size')
        return {k:a.read(k) for k in keys}
def readrows(b):
    x=[tuple(int(t) for t in v.split(b',')) for v in b.splitlines()]
    check(csv(x)==b,'encoding');return x
def result_ref(b):
    rows=readrows(b);used=collections.Counter();outcomes=[];last={}
    for r in rows:
        check(len(r)==18)
        k,i,t,e,spent,on,halted,exp,has,pe,pr,pv,pk,issued,oe,rev,value,kind=r
        check(not last.get(k,False) or halted,'terminal')
        if issued:
            check(not halted and on and t<exp and oe==e and rev==used[k]+1 and value==rev**2 and kind==0,'grant')
            used[k]+=1
            outcomes.append((k,i,oe,rev,value,kind))
        check(used[k]==spent and spent<=4,'cap')
        last[k]=halted
    check(all(last.values()),'missing halt')
    return csv(outcomes)
def inspect(p,logs,as_pro=False):
    a=readz(p,{'binding.json','metadata.json','state.csv','readback.csv','loop-input.csv','loop-state.csv','loop-output.csv'})
    b=json.loads(a.pop('binding.json'));meta=json.loads(a['metadata.json'])
    probe=root/'RCC-Pro-Trial.pyz'
    with zipfile.ZipFile(probe) as z:q=json.loads(z.read('request.json'))
    check(b==dict(q,probe_hash=sha(probe.read_bytes()),outputs={k:sha(v) for k,v in a.items()}),'bundle or challenge')
    check(meta['operating_scope']=='OFFLINE_FIXTURE_ONLY' and meta['physical_stop'] is False and meta['hardware_attestation'] is False)
    host=meta['host']
    reported_pro=host.get('product')=='MacBook Pro' and host.get('model')!=q['source'].get('model')
    if as_pro:check(reported_pro,'missing distinct Pro metadata')
    for actual,ref,out in [('state.csv','reference.csv','readback.csv'),('loop-state.csv','loop-reference.csv','loop-output.csv')]:
        data=(logs/ref).read_bytes()
        check(a[actual]==data,'state trace '+actual)
        check(result_ref(data)==a[out],'final table '+out)
    check(a['loop-input.csv']==(logs/'loop-input.csv').read_bytes(),'feedback input')
    check(meta['reports']==780 and meta['trial_steps']==12480,'bench totals')
    expected=[dict(exit_at=case,code=code,accepted_old=0,accepted_new=new,
                stored_before_retry=before,stored_after=after,halted=halt)
        for case,code,before,new,after,halt in [('before',71,0,1,1,0),('after',72,1,1,2,0),('stopped',72,0,0,0,1)]]
    check(meta['crash']==expected,'recovery')
    return dict(synthetic_rows=12480,authorized_reports=780,loop_steps=23,loop_reports=3,planned_exits=3,
        state_mismatches=0,effect_mismatches=0,actual_device_role='PRO_SELF_REPORT' if reported_pro else 'LOCAL_OR_UNVERIFIED',
        trial_digest=sha(a['readback.csv']),loop_digest=sha(a['loop-output.csv']),field='HOLD')
if __name__=='__main__':
    try:
        check(len(sys.argv) in (2,3) and (len(sys.argv)==2 or sys.argv[2]=='--expect-pro'),'arguments')
        print(json.dumps(inspect(Path(sys.argv[1]),root/'evidence/proof',len(sys.argv)==3),indent=2))
    except Exception as ex:
        print('REJECT',type(ex).__name__);sys.exit(2)
