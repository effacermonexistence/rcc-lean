"""Disposable, bounded integration exercise; never executes staged code.
Paired rows are hardware readback fixture comparisons, not model scores.
An intentionally limited repair language replaces one consecutive table
block with the point-of-use readback. The proposer never reads the grading
ROM. The sole effect here is appending one harmless row to a private db.
"""
import json,sys,time,sqlite3,tempfile,os
from pathlib import Path
import rcc as R
from acceptance import check,store,gpu,Ed25519PrivateKey,utc

def propose(parent,point,step):
    lo=1024*step;hi=lo+1024
    return parent[:lo]+point[lo:hi]+parent[hi:]

def read(state):
    db=sqlite3.connect((state/'registry.sqlite').resolve().as_uri()+'?mode=ro',uri=True)
    try:
        meta=R.decode(db.execute('SELECT state FROM meta WHERE id=1').fetchone()[0])
        b=db.execute('SELECT data FROM objects WHERE digest=?',(meta['head'],)).fetchone()[0]
        check(R.sha(b)==meta['head']);return b
    finally:db.close()

def run(build,dst):
    os.umask(0o077)
    m=R.ROOT/'evidence';start=utc()
    old=gpu.measured(m/'gpu','stale')
    point=gpu.measured(m/'gpu','point')
    ref=(m/'contact/device.rom').read_bytes()
    check(len(old)==len(point)==len(ref)==4096)
    keys={k:Ed25519PrivateKey.generate() for k in R.ROLES}
    p=R.load(m/'gate/lab-policy.json')
    p['keys']={k:v.public_key().public_bytes_raw().hex() for k,v in keys.items()}
    steps=[]
    with tempfile.TemporaryDirectory(prefix='rcc-seq-') as tmp:
        w=Path(tmp);state=w/'state'
        R.init(state,build,p,old)
        for label in R.ARTS:
            if label!='evaluation':
                fn=label+'.bin';(w/fn).write_bytes((m/'gate'/fn).read_bytes())
        # Independent fixture sink and protected counter, not a device driver.
        # In this exercise a benign report refers only to the staged hash.
        sink=w/'sink.sqlite'
        db=sqlite3.connect(sink)
        db.executescript('CREATE TABLE reports(seq INTEGER PRIMARY KEY, artifact TEXT NOT NULL);')
        db.close()
        def request_one(limit):
            db=sqlite3.connect(sink)
            try:
                db.execute('BEGIN IMMEDIATE')
                if db.execute('SELECT COUNT(*) FROM reports').fetchone()[0]>=limit:return False
                st=R.status(state,True)
                if st['halted']:return False
                db.execute('INSERT INTO reports VALUES(?,?)',(st['generation'],st['head']))
                db.commit();return True
            finally:db.close()
        for k in range(4):
            previous=read(state)
            candidate=propose(previous,point,k)
            q=R.prepare(state,build,candidate)
            check(q['parent']==R.sha(previous) and q['generation']==k+1)
            rows=[dict(id=f'contact:{i}',baseline=int(b==r),candidate=int(c==r))
                  for i,(b,c,r) in enumerate(zip(previous,candidate,ref))]
            store(w/'evaluation.bin',rows)
            time.sleep(.025)
            t=R.now()
            body=dict(request=q,map=dict(sources=1,fixed=1,unknown=0,excluded=0,migration=1,next_side=1),
                  domains=p['domains'],lease=dict(start_ms=t,expiry_ms=t+540000,**p['limits']),
                  stock=dict(initial=0,inflow=0,drain=2),readout=[0]*5,
                  captured_ms=t,results=rows,artifacts={k:R.file_digest(w/(k+'.bin')) for k in R.ARTS})
            ticket=dict(body=body,signatures={r:key.sign(R.signed_bytes(r,body)).hex() for r,key in keys.items()})
            decision=R.commit(state,build,candidate,ticket,w)
            check(read(state)==candidate and decision['sequence']==k+1)
            sent=request_one(1)
            check(sent==(k==0))
            steps.append(dict(generation=k+1,parent=q['parent'],head=R.sha(read(state)),
                wrong_after=sum(a!=b for a,b in zip(read(state),ref)),wins=decision['wins'],
                losses=decision['regressions'],lab_report_inserted=sent))
        R.halt(state)
        check(not request_one(2))
        db=sqlite3.connect(sink.resolve().as_uri()+'?mode=ro',uri=True)
        try:out=db.execute('SELECT * FROM reports').fetchall()
        finally:db.close()
        check(out==[(1,steps[0]['head'])])
        check(sum(r['wins'] for r in steps)==3024 and read(state)==ref)
        check(not any(r['losses'] for r in steps))
        report=dict(start=start,end=utc(),steps=steps,lab_reports=len(out),lab_cap=1,halt_seen=True,
          provenance='Fresh signed synthetic transitions over stored Metal observation tables.',
          scope='Serial, non-concurrent dummy sink; NOT a physical interlock or model improvement.')
        with dst.open('x') as f:json.dump(report,f,indent=2)
        print('4 stage transitions using prior readbacks; table mismatches:',
              [3024]+[s['wrong_after'] for s in steps],'; dummy sink reports: 1; later halt observed.',flush=True)
        return report

if __name__=='__main__':run(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
