"""Metal branch: a private mapped, inert output sink. No electrical control."""
from pathlib import Path
import tempfile,os,time,sys,struct,subprocess as sp,select
from observe import h,check,utc,root,cmd,write
import json
def bitmap(k):return (8 if k%16==13 else 0)|(4032 if k&32 else 0)
veto=struct.pack('<512I',*(bitmap(i) for i in range(512)))
modes=('fresh','stale')
def run(dst):
    check(sys.platform=='darwin' and os.getuid()!=0)
    os.umask(0o077);dst.mkdir(mode=0o700)
    (dst/'input.bin').write_bytes(veto)
    with tempfile.TemporaryDirectory(prefix='rcc-gap-gpu-') as tmp:
        base=Path(tmp)
        exe=base/'gpu'
        flags='-O2 -arch arm64 -fobjc-arc -Wall -Wextra -Werror -framework Metal -framework Foundation'.split()
        cmd('xcrun','clang',*flags,'scope.m','-o',exe,cwd=root,env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(base/'cache')))
        summary=dict(start=utc(),exe=h(exe.read_bytes()),flags=flags,
          sources={k:h((root/k).read_bytes()) for k in ('scope.m','scope.metal','metal_lab.py')},cases={})
        for j,name in enumerate(modes):
            wd=base/name;wd.mkdir(mode=0o700);log=[]
            with sp.Popen([exe,root/'scope.metal',str(j)],stdin=sp.PIPE,stdout=sp.PIPE,
                        stderr=sp.PIPE,cwd=wd,bufsize=0) as p:
                def hear(label):
                    check(select.select([p.stdout],[],[],20)[0],label)
                    row=p.stdout.readline().decode().strip()
                    if not row.startswith(label):raise RuntimeError((label,row,p.stderr.read(350)))
                    log.append([time.monotonic_ns(),row])
                def scan(key):
                    raw=(wd/'out.bin').read_bytes()
                    log.append([time.monotonic_ns(),key+' '+h(raw)])
                    (dst/(name+'.'+key)).write_bytes(raw)
                try:
                    hear('GPU 4 ');hear('PENDING ');scan('before')
                    log.append([time.monotonic_ns(),'SEND '+h(veto)])
                    check(p.stdin.write(veto)==len(veto))
                    hear('GPU 4 ');hear('DRAINED');check(p.wait(timeout=6)==0)
                    scan('after')
                finally:
                    if p.poll() is None:p.kill();p.wait()
            summary['cases'][name]=log
        summary['end']=utc();write(dst/'capture.json',summary)
    for m in modes:
        data,states=decode(dst,m)
        (dst/(m+'.csv')).write_bytes(data)
        (dst/(m+'.state.csv')).write_bytes(states)
def decode(dst,m):
    b=json.loads((dst/'capture.json').read_text());l=b['cases'][m]
    check(all(h((root/k).read_bytes())==b['sources'][k] for k in ['scope.m','scope.metal','metal_lab.py']))
    check([x.split()[0] for _,x in l]==['GPU','PENDING','before','SEND','GPU','DRAINED','after'])
    check([n for n,_ in l]==sorted(n for n,_ in l))
    for a in [0,4]:
        _,status,start,end=l[a][1].split()
        check(status=='4' and 0<float(start)<=float(end))
    check((dst/'input.bin').read_bytes()==veto and l[3][1]=='SEND '+h(veto))
    pre=(dst/(m+'.before')).read_bytes()
    raw=(dst/(m+'.after')).read_bytes()
    check(l[2][1]=='before '+h(pre) and l[6][1]=='after '+h(raw))
    check(pre==bytes(61440*4)+struct.pack('<I',0x52530000)*512+bytes((65536-61440-512)*4),'before')
    values=struct.unpack('<65536I',raw)
    check(values[61440:]==tuple([0x52530000]*512+[0x52540000|bitmap(i) for i in range(512)]+[0]*(65536-62464)))
    records=[];frames=[]
    for slot in range(6144):
        k,i=divmod(slot,12)
        w=values[slot*9:slot*9+9];s=values[55296+slot]
        check(not s&~0x3f7fff,'reserved bits')
        if any(w):records.append(w)
        check(bool(any(w))==bool(s&1<<21),'decision vs actual write')
        frames.append((k,i,s&15,(s>>4)&255,(s>>12)&7,(s>>16)&15,(s>>20)&1,(s>>21)&1))
    def csv(rows):return ''.join(','.join(map(str,x))+'\n' for x in rows).encode()
    return csv(records),csv(frames)
def audit(dst,host,log):
    r={}
    for m in modes:
        data,state=decode(dst,m)
        check(data==(dst/(m+'.csv')).read_bytes()==(host/m/'effects.csv').read_bytes(),m+' output mismatch')
        check(state==(dst/(m+'.state.csv')).read_bytes()==(host/m/'state.csv').read_bytes(),m+' state mismatch')
        if m=='fresh':
            check(data==(log/'lean.csv').read_bytes() and state==(log/'state.csv').read_bytes(),'reference mismatch')
        r[m]=dict(slots=len(state.splitlines()),records=len(data.splitlines()),digest=h(data))
    return r
if __name__=='__main__':
    d=Path(sys.argv[1]).resolve();run(d);print(audit(d,root/'evidence/host1',root/'evidence/proof'))
