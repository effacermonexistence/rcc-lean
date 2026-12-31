"""Fresh on-device measurements and portable readback verifier."""
from pathlib import Path
import struct,sys,os,time,json,tempfile,subprocess as sp,select,platform,datetime
from capture import ROOT,sha,utc,check
def word(z):return struct.pack('<4096I',*z)
inputs=struct.pack('<4096H',*(i//8 for i in range(4096)))
names=['direct','stale','point']
def build(root):
    check(sys.platform=='darwin' and platform.machine()=='arm64')
    root.mkdir(0o700);os.umask(0o077)
    with tempfile.TemporaryDirectory(prefix='rcc-metal-') as td:
        d=Path(td);exe=d/'probe';src=ROOT/'lab'
        args='xcrun clang -arch arm64 -O2 -fobjc-arc -Wall -Wextra -Werror -framework Metal -framework Foundation'.split()
        sp.run(args+[src/'metal.m','-o',exe],check=True,timeout=90,env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(d/'modules')))
        stats={'start':utc(),'compiler':args,'exe':sha(exe.read_bytes()),'sources':{f:sha((src/f).read_bytes()) for f in ['device.metal','metal.m','gpu.py']},'captures':{}}
        (root/'input.bin').write_bytes(inputs)
        for i,name in enumerate(names):
            w=d/name;w.mkdir(0o700)
            rows=[]
            with sp.Popen([exe,src/'device.metal',str(i)],cwd=w,stdin=sp.PIPE,stdout=sp.PIPE,bufsize=0) as p:
                def rx(tag):
                    check(select.select([p.stdout],[],[],12)[0],'timeout')
                    v=p.stdout.readline().decode().strip()
                    check(v.startswith(tag),v);rows.append([time.monotonic_ns(),v])
                def sample(tag):
                    data=(w/'out.bin').read_bytes()
                    (root/(name+'.'+tag)).write_bytes(data)
                    rows.append([time.monotonic_ns(),tag+' '+sha(data)])
                rx('GPU 4 ');rx('PENDING ')
                sample('before')
                rows.append([time.monotonic_ns(),'SEND '+sha(inputs)])
                check(os.write(p.stdin.fileno(),inputs)==len(inputs))
                rx('GPU 4 ');rx('DRAINED')
                check(p.wait(timeout=5)==0);sample('after')
            stats['captures'][name]=rows
        stats['end']=utc()
        (root/'gpu.json').write_text(json.dumps(stats,indent=2)+'\n')
def audit(root,rom):
    meta=json.loads((root/'gpu.json').read_text())
    check((root/'input.bin').read_bytes()==inputs)
    for f in ('metal.m','device.metal','gpu.py'):
        check(meta['sources'][f]==sha((ROOT/'lab'/f).read_bytes()))
    early=word(0x12000000|(151<<8)|int(j%4!=0) for j in range(4096))
    expected=word(0x23000000|((j//8)<<8)|v for j,v in enumerate(rom))
    info={}
    for m in names:
        rows=meta['captures'][m]
        check([a[1].split()[0] for a in rows]==['GPU','PENDING','before','SEND','GPU','DRAINED','after'])
        check(all(a[0]<=b[0] for a,b in zip(rows,rows[1:])))
        b=(root/(m+'.before')).read_bytes();f=(root/(m+'.after')).read_bytes()
        check(rows[2][1]=='before '+sha(b) and rows[6][1]=='after '+sha(f) and rows[3][1]=='SEND '+sha(inputs))
        check(b==bytes(32768)+early+bytes(16384),'pre-release mapping')
        check(f[:16384]==expected and f[32768:]==b[32768:])
        out=struct.unpack('<4096I',f[16384:32768])
        check(all(v in (0,0x65000000+j) for j,v in enumerate(out)))
        diff=[j for j,v in enumerate(out) if bool(v)!=bool(rom[j]&8)]
        check(all(bool(v)==(bool(rom[j]&8) or (m=='stale' and bool(j%4))) for j,v in enumerate(out)))
        for i in [0,4]:
            _,status,x,y=rows[i][1].split()
            check(status=='4' and 0<float(x)<=float(y))
        info[m]=dict(rows=4096,stores=sum(map(bool,out)),mismatches=len(diff),first=diff[:1],board=rows[1][1][8:])
    return info
def measured(root,m):
    f=(root/(m+'.after')).read_bytes()
    ctr=struct.unpack('<4096I',f[:16384]);out=struct.unpack('<4096I',f[16384:32768])
    return bytes((w&23)|(8 if v else 0) for w,v in zip(ctr,out))
if __name__=='__main__':
    root=Path(sys.argv[1]).resolve()
    if not root.exists():build(root)
    print(json.dumps(audit(root,(ROOT/'evidence/contact/device.rom').read_bytes()),indent=2))
