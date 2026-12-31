#!/usr/bin/env python3
"""Recheck frozen sources and both local observation runs, without Apple GPU access."""
import sys,subprocess as sp,json,tempfile,zipfile
from pathlib import Path
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'src'))
from check import audit,ck,sha,load
import bounds,negative

def manifest(text):
    rows=[ln.split('  ',1) for ln in text.splitlines()]
    values={n:h for h,n in rows}
    ck(len(rows)==len(values),'duplicate manifest names')
    return values
def parent():
    with zipfile.ZipFile(root/'parent/RCC-Reality-Frontier.zip') as z:
        base='RCC-Reality-Frontier/'
        m=manifest(z.read(base+'SHA256SUMS.txt').decode())
        ck({base+i for i in m}|{base+'SHA256SUMS.txt'}==set(z.namelist()),'parent names')
        for n,h in m.items():ck(sha(z.read(base+n))==h,n)
        print('Parent:',len(m),'payload digests match; no new Lean compilation.')
def observations():
    parent()
    q=root/'evidence'
    a=audit(q/'m5');ck(a==load(q/'summary.json'))
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        with zipfile.ZipFile(q/'repeat.zip') as z:
            ck(len(z.namelist())==len(set(z.namelist())) and z.testzip() is None)
            ck(set(z.namelist())=={p.name for p in (q/'m5').iterdir()})
            for name in z.namelist():
                ck(Path(name).name==name and name not in ('.','..'))
                b=z.read(name);(d/name).write_bytes(b)
                if name.endswith('.bin'):ck(b==(q/'m5'/name).read_bytes(),name)
        b=audit(d);ck(b==load(q/'repeat-summary.json'))
    skip={'start','end','individual_ms','closed_to_drained_ms_observed_including_barrier'}
    ck({k:v for k,v in a.items() if k not in skip}=={k:v for k,v in b.items() if k not in skip})
    print('Matched paired M5 observations:',a['runs'],'+ ',b['runs'],'sessions;',a['raw_images'],'identical image pairs.')
    print('Per run: STOP after final GPU submission ->',a['post_close_new_slots']['published'],'residual slots.')
    print('Per run: STOP during private staging ->',a['post_close_new_slots']['private'],'residual slots.')
    print('Post-drain rejected requests:',a['post_ack_rejected']+b['post_ack_rejected'])
    ck(negative.run()==load(q/'negative.json'))
    ck(bounds.all_cases()==load(q/'bounds.json'))
    print('8 evidence mutations rejected; finite closures and three broken model variants reproduced.')
def check_signature():
    m=root/'scope.sha256'
    p=m.read_bytes();rows=manifest(p.decode())
    listed=set(rows)
    omitted={'scope.sha256','seal/signer.pem','seal/scope.sig','seal/signing.log'}
    files={str(f.relative_to(root)) for f in root.rglob('*') if f.is_file()}
    ck(files==(listed|omitted) and not listed.intersection(omitted),'unexpected package member')
    for n,h in rows.items():
        f=root/n;ck(not f.is_symlink() and f.resolve().is_relative_to(root) and sha(f.read_bytes())==h,n)
    def sig(x):
        return sp.run(['openssl','dgst','-sha256','-verify','seal/signer.pem','-signature','seal/scope.sig'],
                       input=x,capture_output=True,cwd=root).returncode
    ck(sig(p)==0 and sig(p+b'\x01')!=0,'signature')
    print('Signed manifest:',len(listed),'files; OpenSSL accepted; changed message rejected.')
if __name__=='__main__':
    check_signature();observations();print('PASS (recorded boundary tests only)')
