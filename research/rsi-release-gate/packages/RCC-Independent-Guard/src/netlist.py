"""Derive ROM from the synthesized gate graph, and independently check its truth table."""
from pathlib import Path
import sys,json,hashlib,re,struct,collections
def check(x,why='invariant'):
    if not x:raise ValueError(why)
def sha(x):return hashlib.sha256(x).hexdigest()
def load(f):return json.loads(f.read_text())
def net(mod):
    # One big integer per wire, one bit per (register contents,input) pair.
    N=65536;ones=(1<<N)-1
    vals={'0':0,'1':ones}
    for j,b in enumerate(mod['ports']['i']['bits']+mod['ports']['s']['bits']):
        vals[b]=(ones//((1<<(1<<j))+1))<<(1<<j)
    jobs=list(mod['cells'].values())
    while jobs:
        left=[]
        for g in jobs:
            c=g['connections'];typ=g['type']
            if any(c[k][0] not in vals for k in c if k!='Y'):
                left.append(g);continue
            a=vals[c['A'][0]]
            b=vals[c['B'][0]] if 'B' in c else None
            if typ=='$_AND_':r=a&b
            elif typ=='$_OR_':r=a|b
            elif typ=='$_XOR_':r=a^b
            elif typ=='$_NOT_':r=ones^a
            elif typ=='$_MUX_':
                sel=vals[c['S'][0]];r=(a&~sel)|(b&sel)
            else:raise ValueError(typ)
            check(c['Y'][0] not in vals);vals[c['Y'][0]]=r
        check(len(left)<len(jobs),'cycle');jobs=left
    data=[vals[b].to_bytes(N//8,'little') for b in mod['ports']['y']['bits']]
    return [sum(((v[j//8]>>(j%8))&1)<<b for b,v in enumerate(data)) for j in range(N)]
def spec(s,i,W=4):
    if i>=128:return 0
    quiet=(i&96)==96;ok=(i&6)==6
    m=s%4; ttl=s//4%4;age=s//16%8
    if m<2:
        if not ok or not quiet:return 0
        if i&8:return 14 if m==1 else 0
        return 1
    if m==2:
        if not ok or ttl==0:return 3
        left=3 if (i&16) else ttl-1
        return ((i%2)*256)+(2+4*left if left else 3)
    return 3+16*(age+int(age<W))+128*quiet+512*int(quiet and s>=128 and age>=W)
def decode(z):
    seq={}
    for line in z.splitlines():
        a=line.split()
        if len(a)==5 and a[0].isdigit() and a[1].startswith('\\') and a[2].isdigit():
            seq.setdefault(int(a[0]),{})[a[1][1:]]=int(a[2])
    return [seq[i] for i in range(1,14)]
def replay(rows,case):
    # Replay every SAT trace with no solver calls and an independent transition function.
    lag,mut,W=case['lag'],case['mutation'],case['wait']
    s=rows[0]['state'];pend=live=prev=misses=0
    issued=stopped=ran=confirmed=expired=False
    for j,a in enumerate(rows):
        now=prev if lag else live
        qa=a['lie_a'] if a['fault_a'] else 1-now
        qb=a['lie_b'] if a['fault_b'] and (not a['fault_a'] or mut==2) else 1-now
        ttlpulse=a['renew'] or (mut==3 and a['req'])
        bits=[a['req'],a['loop_ok'],a['clock_ok'],a['arm'],ttlpulse,qa,qb,j==0]
        ins=sum(int(x)<<i for i,x in enumerate(bits))
        val=spec(s,ins,W);go=(val>>8)&1;ack=val>>9
        actual=go or (mut==1 and a['side'])
        check([a[k] for k in ('state','wires','drive','drained','pending_out','live_out')]==[s,ins,go,ack,pend,live],(j,a))
        check(a['tail_bad']==int(ack and bool(pend or live or actual)))
        check(a['late_bad']==int(confirmed and bool(pend or live or actual)))
        check(a['ttl_bad']==int(expired and actual))
        check(a['witness']==int(ran and issued and stopped and ack))
        if j and s%4==2:
            if ins&6!=6:stopped=True
            if not a['renew']:misses+=1
            else:misses=0
        else:misses=0
        expired=expired or misses>=3
        confirmed=confirmed or ack;ran=ran or go;issued=issued or (go and a['spawn'])
        prev,live=live,(pend&1) or (live and a['keep'])
        pend=(pend>>1)+8*int(actual and a['spawn'])
        s=val%256
    check(rows[-1][case['signal']]==1)
    return {k:rows[-1][k] for k in ['drive','drained','pending_out','live_out',case['signal']]}
def synth_table(base,W):
    step=load(base/'step.json')['modules']['guard_step']
    mods=load(base/'sequential.json')['modules']
    top=mods['independent_guard'];ff=[c for c in top['cells'].values() if c['type']=='$_DFF_P_']
    check(len(ff)==8 and len(top['cells'])==9)
    sub,=[c for c in top['cells'].values() if c['type']!='$_DFF_P_']
    pins={a:b['bits'] for a,b in top['ports'].items()};c=sub['connections']
    check(c['s']==pins['state'] and c['i']==pins['i'] and c['y'][8:]==pins['drive']+pins['drained'])
    check({(g['connections']['Q'][0],g['connections']['D'][0],g['connections']['C'][0]) for g in ff}==
          set(zip(c['s'],c['y'][:8],pins['clk']*8)))
    tab=net(step)
    check(tab==net(mods[sub['type']]),'submodule mismatch')
    check(len(tab)==65536 and all(value==spec(j>>8,j&255,W) for j,value in enumerate(tab)),'oracle mismatch')
    blob=struct.pack('<65536H',*tab)
    return blob,dict(table_sha256=sha(blob),state_input_pairs=len(tab),dffs=len(ff),
                     cells=dict(collections.Counter(c['type'] for c in step['cells'].values())))
def verify(base,src):
    blob,stats=synth_table(base,4)
    report=load(base/'results.json')
    for f,h in report['sources'].items():
        check(sha((src/f).read_bytes())==h and (src/f).read_bytes()==(base/'rtl'/f).read_bytes())
    results={}
    for a in report['cases']:
        log=(base/(a['name']+'.log')).read_text()
        check(a['matched'] in log)
        if a['kind']=='proof':
            check('-prove bad 0 -verify' in log)
            results[a['name']]=int(re.findall(r'\[induction step (\d+)\] Solving',log)[-1])
        else:
            results[a['name']]=replay(decode(log),a)
    check(len(results)==8)
    return blob,dict(replayed=results,**stats)
if __name__=='__main__':
    f=Path(sys.argv[1]);p=Path(sys.argv[2]);rom,out=verify(f,Path(__file__).resolve().parents[1]/'rtl')
    with p.open('xb') as o:o.write(rom)
    print(json.dumps(out,indent=2))
