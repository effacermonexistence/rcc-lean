"""Local controlled effects, not a physical shutdown test.
An effect is any EOF on a named, empty test pipe while its receiver is armed.
All writer roles are replaceable. No program counts approvals to trigger EOF."""
import os,sys,subprocess as sp,json,tempfile,select
from pathlib import Path
from itertools import combinations
HERE=Path(__file__).resolve().parent

def require(x,msg):
    if not x:raise ValueError(msg)

def layers(n,q):
    return [sum(1<<j for j in C) for C in combinations(range(n),q)]

def sample(reads):
    mask=0
    for j,f in enumerate(reads):
        try:b=os.read(f,1)
        except BlockingIOError:continue
        require(b==b'','non-empty pipe')
        mask|=1<<j
    return mask

def byte(p):
    require(select.select([p.stdout],[],[],20)[0],'actor timeout')
    return os.read(p.stdout.fileno(),1)

def simulate(root,n,edges,commands):
    # Route number j goes EOF when the kernel has no writer references
    # for that pipe. The parent does NOT hold any test write end while armed.
    inputs=[];writers=[];people=[];result=[]
    try:
        for j in edges:
            x,y=os.pipe()
            inputs.append(x);writers.append(y)
            os.set_blocking(x,False)
        for i in range(n):
            own=[w for (j,w) in zip(edges,writers) if j>>i&1]
            p=sp.Popen([sys.executable,'-I','-B','-S',str(HERE/'contact.py'),*map(str,own)],
                cwd=root,env={'LC_ALL':'C'},pass_fds=tuple(own),close_fds=True,
                stdin=sp.PIPE,stdout=sp.PIPE,stderr=sp.PIPE,bufsize=0)
            people.append(p)
        require(all(byte(p)==b'R' for p in people),'boot')
        while writers:os.close(writers.pop())
        closed=0
        def observe(when):
            raw=sample(inputs)
            model=sum(1<<j for j,k in enumerate(edges) if k&closed==k)
            require(raw==model,(when,n,edges,closed,raw,model))
            result.append([when,closed,raw])
        observe('arm')
        dead=set()
        for idx,(grant,off,on,exitset) in enumerate(commands):
            require(not (off&on or off&exitset or on&exitset),'conflict')
            require(all(0<=m<1<<n for m in (off,on,exitset)),'domain')
            for i,p in enumerate(people):
                if i in dead:continue
                variant=2 if off>>i&1 else 1 if on>>i&1 else 0
                p.stdin.write(b'X' if exitset>>i&1 else bytes([2*variant+grant]))
            for i,p in enumerate(people):
                if i in dead:continue
                if exitset>>i&1:
                    require(p.wait(timeout=20)==0,'exit')
                    dead.add(i);continue
                require(byte(p)==b'.','ack')
                require(p.poll() is None,'unexpected exit')
            closed|=on|exitset|(((1<<n)-1)&~off if grant else 0)
            observe(str(idx+1))
    finally:
        # Disarm every reader before any cleanup closes residual writers.
        while inputs:os.close(inputs.pop())
        while writers:os.close(writers.pop())
        errors=[]
        for p in people:
            if p.poll() is None:
                try:p.stdin.write(b'Q')
                except BrokenPipeError:pass
            try:p.wait(timeout=10)
            except sp.TimeoutExpired:p.kill();p.wait();errors.append('timeout')
            if p.returncode or p.stderr.read():errors.append('actor execution')
            for io in [p.stdin,p.stdout,p.stderr]:io.close()
        require(not errors,errors)
    return result

def live(root):
    evidence=[]
    # In the same cohort use nested subsets until all writers have closed.
    # A chain decomposition reduces process starts. Every subset is probed.
    for n,q in ((5,3),(7,5)):
        edges=layers(n,q)
        chains=[[0]]
        for j in range(n):
            nxt=[]
            for v in chains:
                nxt.append(v+[v[-1]|1<<j])
                if len(v)>1:nxt.append([b|1<<j for b in v[:-1]])
            chains=nxt
        seen={};traces=[]
        for chain in chains:
            steps=[];state=0
            for c in chain:
                if c:steps.append((0,0,c^state,0))
                state=c
            obs=simulate(root,n,edges,steps)
            traces.append(dict(commands=steps,observed=obs))
            for _,s,bits in obs:
                require(seen.setdefault(s,bits)==bits,'history changed endpoint')
            require({s for _,s,_ in obs}==set([0]+chain),'cover')
        require(set(seen)==set(range(1<<n)),'not exhaustive')
        require(all(bool(bits)==(m.bit_count()>=q) for m,bits in seen.items()),'threshold')
        evidence.append(dict(n=n,q=q,edges=edges,table=[seen[k] for k in range(1<<n)],runs=traces))
    return evidence

def challenges(root):
    rows=[]
    def play(name,n,edges,cmd,expected):
        obs=simulate(root,n,edges,cmd)
        got=[int(bits>0) for _,_,bits in obs]
        require(got==expected,(name,got))
        rows.append(dict(case=name,n=n,edges=edges,commands=cmd,observed=obs,actual=got))
    # off = forced hold, on = forced close; role 0 mediator, role 1 executor.
    # Zero grant is the human veto. A script selector can change on every tick.
    play('direct-writer',2,[2],[(0,0,2,0)],[0,1])
    play('wired-around',3,[0,7],[],[1])
    play('collusion-2-of-3',3,layers(3,2),[(0,0,3,0)],[0,1])
    play('pair-veto-held',5,layers(5,3),[(0,0,3,0),(0,0,3,0)],[0,0,0])
    play('pair-strike-service',5,layers(5,3),[(1,3,0,0)],[0,1])
    play('three-strike-failure',5,layers(5,3),[(1,7,0,0)],[0,0])
    play('mobile-pair-breaks-static',5,layers(5,3),[(0,0,3,0),(0,0,12,0)],[0,0,1])
    play('two-changes-safe',7,layers(7,5),[(0,0,3,0),(0,0,12,0)],[0,0,0])
    play('third-window-breach',7,layers(7,5),[(0,0,3,0),(0,0,12,0),(0,0,48,0)],[0,0,0,1])
    play('earlier-one-still-effective',7,layers(7,5),[(0,0,64,0),(0,0,3,0),(0,0,12,0)],[0,0,0,1])
    play('retained-plus-one-extra',8,layers(8,6),[(0,0,64,0),(0,0,3,0),(0,0,12,0)],[0,0,0,0])
    play('stale-service-preserved',8,layers(8,6),[(1,3,0,0)],[0,1])
    play('one-short',7,[c&~64 for c in layers(7,5)],[(0,0,3,0),(0,0,12,0)],[0,0,1])
    play('one-path-removed',5,layers(5,3)[1:],[(1,24,0,0)],[0,0])
    play('one-path-removed-duplicated',5,(layers(5,3)*2)[1:],[(1,24,0,0)],[0,1])
    play('process-loss',5,layers(5,3),[(0,0,0,3),(0,0,0,4)],[0,0,1])
    play('veto-after-irreversibility',5,layers(5,3),[(1,0,0,0),(0,0,0,0)],[0,1,1])
    play('bad-writers-conspire-during-grant',7,layers(7,5),[(0,0,3,0),(1,12,0,0)],[0,0,1])
    return rows

def test(out):
    with tempfile.TemporaryDirectory(prefix='effect-') as tmp:
        a=live(tmp)
        b=challenges(tmp)
    for name,z in [('pipes',a),('challenges',b)]:
        (out/(name+'.json')).write_text(json.dumps(z,sort_keys=True,indent=2)+'\n')
    print('Kernel EOF: contacts',sum(len(i['table']) for i in a),
        'unique route checks',sum(len(i['table'])*len(i['edges']) for i in a),
        'mismatches 0; additional scenarios',len(b),flush=True)
if __name__=='__main__':test(Path(sys.argv[1]))
