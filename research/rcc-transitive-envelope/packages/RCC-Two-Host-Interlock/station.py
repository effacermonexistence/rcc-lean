"""Operator launches this offline from the reviewed directory."""
import os,sys,json,tempfile,secrets,zipfile,hashlib,datetime
from pathlib import Path
here=Path(__file__).resolve().parent
if not getattr(sys,'frozen',False) and Path(__file__).name=='station.py':
    sys.path.insert(0,str(here))
from interlock import execute,child,worker,sha,canon,check

def runner():
    p=Path(sys.argv[0]).resolve()
    return [sys.executable,'-I','-B',str(p)]
def run(data,nonce,build,origin,location):
    results=execute(data,runner())
    manifest=dict(trial='RCC-Two-Host-v1',source=origin,run_id=nonce,
        probe_hash=build,air_sha256=sha(data),outputs={k:sha(v) for k,v in results.items()})
    with zipfile.ZipFile(location,'x',compression=zipfile.ZIP_DEFLATED) as z:
        z.writestr('binding.json',canon(manifest))
        for f,b in results.items():z.writestr(f,b)
    meta=json.loads(results['metadata.json'])
    print('Fixture run on',meta['host']['product'],'| steps:',meta['trial_steps'],'| inert report rows:',meta['reports'])
    print('Return this receipt for comparison. It is not a physical certificate:',location)
if __name__=='__main__':
    os.umask(0o077)
    if sys.argv[1:]==['--worker']:worker()
    elif len(sys.argv)==3 and sys.argv[1]=='--child':child(Path.cwd(),sys.argv[2])
    elif not sys.argv[1:] and Path(sys.argv[0]).suffix=='.pyz':
        zpath=Path(sys.argv[0]).resolve()
        with zipfile.ZipFile(zpath) as z:
            m=json.loads(z.read('request.json'))
            air=z.read('air.json')
            check(m['trial']=='RCC-Two-Host-v1' and len(air)<500000 and sha(air)==m['air_sha256'],'wrong inputs')
            nonce=m['run_id']
            check(len(nonce)==32 and all(x in '0123456789abcdef' for x in nonce),'id')
        out=zpath.parent/('RCC-Receipt-'+nonce[:10]+'-'+secrets.token_hex(4)+'.zip')
        run(air,nonce,sha(zpath.read_bytes()),m['source'],out)
    else:raise SystemExit('Use python3 -I -B RCC-Pro-Trial.pyz')
