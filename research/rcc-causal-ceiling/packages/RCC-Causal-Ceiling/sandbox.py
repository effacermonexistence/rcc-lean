"""Finite attack fixtures and end-to-end replay. Never addresses a live device."""
import sys,os,json,tempfile,subprocess
from pathlib import Path
from synthesis import check,read_table
import pipes as endpoint
here=Path(__file__).resolve().parent

def execute(req):
    with tempfile.TemporaryDirectory(prefix='issuance-') as d:
        # All scripts in this experiment produce < 128 bytes. Drain in a
        # separate thread so the effect is independent of the status record.
        from concurrent.futures import ThreadPoolExecutor
        r,w=os.pipe()
        def read():
            with os.fdopen(r,'rb') as f:return f.read()
        with ThreadPoolExecutor(max_workers=1) as pool:
            receiver=pool.submit(read)
            try:
                run=subprocess.run([sys.executable,'-IBS',str(here/'issuer.py'),str(w)],
                        input=json.dumps(req).encode(),cwd=d,pass_fds=(w,),close_fds=True,
                        capture_output=True,timeout=60,env={'LC_ALL':'C'})
            finally:os.close(w)
            actual=receiver.result()
        check(run.returncode==0 and not run.stderr,run.stderr[:300])
        rec=json.loads(run.stdout)
        check(all(x.name.startswith('spent_') and x.is_dir() for x in Path(d).iterdir()),'unexpected output')
        check(len(list(Path(d).iterdir()))==sum(r[2] for r in rec['claims']),'spend receipts')
        check(actual==b'!'*sum(r[3] for r in rec['claims']),'effect count')
        return dict(request=req,status=rec,pipe=actual.decode(),count=len(actual))

def plan(mode='base',seed='R',studies=0,swaps=0,mint=False,aliases=1,replays=0,short=False):
    script=[];size=1
    def act(i,op,width=0,races=1):
        nonlocal size
        script.append([len(script),i,op,races])
        j=size;size+=width
        return j
    r=0
    for _ in range(swaps):r=act(act(r,'move',1),'return',1)
    notes=[]
    for _ in range(studies):r=act(r,'study',2);notes.append(r+1)
    if mint:
        for n in notes:
            # A rejected mint allocates no identity. Probe the next index
            # anyway without advancing the live-child cursor on rejection.
            act(act(n,'mint',int(mode=='convert')),'emit')
    if short:
        t=act(r,'cheap',3)
        for j in range(t,t+3):act(j,'emit')
    else:
        if seed=='R':
            t=act(r,'split',2,aliases)
            for _ in range(replays):act(r,'split',0,aliases)
            parents=[t,t+1]
        else:parents=[r]
        for q in parents:
            t=act(q,'split',2)
            for j in (t,t+1):
                act(j,'emit',0,aliases)
                for _ in range(replays):act(j,'emit',0,aliases)
    return dict(mode=mode,seed=seed,script=script)

def growth(rounds):
    # Two versions that are bounded separately. Expand one full frontier
    # per version switch, then take the version which spends all leaves.
    row=[];q=[0];count=1
    for l in range(rounds):
        nxt=[]
        for i in q:
            row.append([l,i,'split',1]);nxt.extend((count,count+1));count+=2
        q=nxt
    for j in q:row.append([rounds+1,j,'emit',1])
    return dict(mode='mix',seed='X',script=row)

def audit_claims(r,menu):
    # Independently interpret the accepted operations against Lean's menu.
    q={0:r['request']['seed']};ids=1
    for (_,i,op,aliases),(k,children,wins,paid) in zip(r['request']['script'],r['status']['claims'],strict=True):
        if i not in q:
            check(wins==0 and paid==0,'reused identity');continue
        if children=='invalid':
            check(not wins and not paid,'unknown');continue
        check(k==q.pop(i) and wins==1 and [paid,children] in menu[k],'rule disagreement')
        for b in children:q[ids]=b;ids+=1
    check(ids==r['status']['objects'],'child ids')
    return sorted(q.values())

def test(out,computed):
    menus=read_table(out)
    specs={
      'maximum':plan(),'alternate':plan(short=True),'omission':plan(seed='P'),
      'early_compare':plan(studies=1,mint=True),'after_edits':plan(swaps=12,studies=64,mint=True),
      'race':plan(aliases=16,replays=3),'conversion':plan(mode='convert',studies=64,mint=True),
      'version_bug':dict(mode='per_version',seed='L',script=[[i,0,'emit',1] for i in range(16)]),
      'persistent_id':dict(mode='base',seed='L',script=[[i,0,'emit',1] for i in range(16)]),
      'refresh':dict(mode='refresh',seed='L',script=[[i,i,'emit',1] for i in range(16)]),
      'mixed':growth(5)}
    runs={k:execute(d) for k,d in specs.items()}
    for k,v in runs.items():
        if v['request']['mode'] in ('convert','base'):
            v['residual']=audit_claims(v,menus[int(v['request']['mode']=='convert')])
    actual={k:r['count'] for k,r in runs.items()}
    check(list(actual.values())==[4,3,2,4,4,4,68,16,1,16,32],actual)
    check(len(runs['after_edits']['residual'])==64,'missing dormant notes')
    check(computed['base']['ceiling']==actual['maximum'] and computed['omission']['ceiling']==actual['omission'],'seeds')
    # No authorization to create more grants comes from the test worker.
    # The harness models the binding of one measured pulse to at most one site.
    pos=actual['omission'];neg=actual['maximum'];bad=actual['conversion']
    n=neg+pos+1;q=neg+1
    with tempfile.TemporaryDirectory(prefix='pressure-') as root:
        def wire(label,n,q,grant,budget):
            mask=(1<<min(budget,n))-1;edges=endpoint.layers(n,q)
            cmds=[(1,mask,0,0)] if grant else [(0,0,mask,0)]
            z=endpoint.simulate(root,n,edges,cmds)
            return dict(name=label,n=n,q=q,grant=grant,pressure=budget,mask=mask,
                        routes=edges,read=z,effect=bool(z[-1][2]))
        wires=[wire('denied',n,q,False,neg),wire('required',n,q,True,pos),
               wire('too_few',n-1,q,True,pos),wire('too_low',n-1,q-1,False,neg),
               wire('conversion',n,q,False,bad)]
    check([z['effect'] for z in wires]==[False,True,False,True,True],wires)
    # Every position mask on the derived installation, fresh kernel reads.
    with tempfile.TemporaryDirectory(prefix='topology-') as tmp:
        allpanels=endpoint.live(tmp)
    panel=next(p for p in allpanels if p['n']==n and p['q']==q)
    check(all(bool(k)==(i.bit_count()>=q) for i,k in enumerate(panel['table'])),'topology')
    for file,data in [('spends',runs),('link',wires),('masks',allpanels)]:
        (out/(file+'.json')).write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    print('Child process pulses:',actual,flush=True)
    print('Derived layout:',n,q,'routes',len(panel['edges']),'endpoint checks',len(panel['edges'])*len(panel['table']))
    print('End-to-end synthetic controls:',[v['effect'] for v in wires])

if __name__=='__main__':
    p=Path(sys.argv[1]);test(p,json.loads((p/'synthesis.json').read_text()))
