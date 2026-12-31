"""Independent forward traversal, switching, and per-edge transfer oracles."""
import itertools as it,json,hashlib
from pathlib import Path
def require(ok,msg):
    if not ok:raise ValueError(msg)
def decode(num,pairs):
    return {(u,v) for i,(u,v) in enumerate(pairs) if num>>i&1}
def visit(e,u):
    current={u}
    while True:
        later=current|{j for i,j in e if i in current}
        if current==later:return current
        current=later
def switch(a,b):
    # Enumerate all words of length 0,1,2. A violation with no repeated
    # vertex on three sites needs at most two steps.
    for size in (0,1,2):
        for word in it.product((a,b),repeat=size):
            at={0}
            for h in word:at={v for u,v in h if u in at}
            if 2 in at:return False
    return True
def verify(folder):
    folder=Path(folder)
    pairs=list(it.product(range(3),repeat=2))
    maps=bytearray()
    for m in range(512):
        e=decode(m,pairs)
        seen=[visit(e,u) for u in range(3)]
        for r,s in it.product(range(8),repeat=2):
            red=sum(1<<u for u in range(3) if any(r>>v&1 for v in seen[u]))
            maps.append(red+8*int(not red&s))
    simple=[decode(m,[(i,j) for i,j in pairs if i!=j]) for m in range(64)]
    modes=bytearray()
    for a,b in it.product(simple,repeat=2):
        persistent=all(2 not in visit(e,0) for e in (a,b))
        modes.append(int(persistent)+2*int(switch(a,b)))
    transfers=bytearray()
    for m in range(16):
        e=decode(m,it.product(range(2),repeat=2))
        for src,roles,old,new in it.product(range(4),repeat=4):
            reached=src
            for u,v in e:
                if old>>u&1:reached|=1<<v
            transfers.append(int((reached&~new)==0 and not (new&roles)))
    results={}
    for name,buf in [('maps',maps),('switch',modes),('handoff',transfers)]:
        raw=(folder/(name+'.bin')).read_bytes()
        require(buf==raw,'decision mismatch: '+name)
        results[name]=dict(rows=len(buf),sha256=hashlib.sha256(raw).hexdigest(),disagreements=0)
    results['maps']['viable']=sum(v>>3 for v in maps)
    results['switch'].update(fixed_only=modes.count(1),both=modes.count(3),neither=modes.count(0))
    require(modes.count(2)==0 and modes.count(1)>0,'switching separation')
    results['handoff']['accepted']=sum(transfers)
    return results

def lab(root,src):
    capture=json.loads((root/'capture.json').read_text())
    for f,d in capture['metadata']['sources'].items():
        require(f in ('lab/worker.c','controls/Apply.lean','lab/run.py'),'unexpected lab path')
        require(hashlib.sha256((src/f).read_bytes()).hexdigest()==d,'worker sources')
    a=capture['trials'];require(set(a)=={'control','confined-A','confined-B'},'trial names')
    require(a['confined-A']==a['confined-B'],'repeat')
    names='policy ledger voter clock power contact sink'.split()
    before={n:'50' for n in names};before.update(sink='53',work='57')
    for key,r in a.items():
        require(r['before']==before,'wrong initial')
        base=key=='control'
        expected={n:before[n]+('58' if base else '') for n in names}
        expected['work']='57'+bytes(range(16)).hex()
        require(r['after_worker']==expected,'write mismatch')
        if not base:
            require(r['after_broker']==dict(expected,sink='5329'),'wrong sink')
            require(r['lean_receipt'].splitlines()==['0 emit 3 7 41 12 2 1']+[f'{i} hold' for i in range(1,16)],'broker receipt')
    return dict(control_changes=7,restricted_runs=2,restricted_changes_per_run=0,allow_per_run=1,withheld_per_run=15)

if __name__=='__main__':
    import sys
    print(json.dumps(verify(sys.argv[1]),indent=2))
