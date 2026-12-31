"""Local integration testing only. All private keys are in-memory, single-run Ed25519 keys.
No external trust anchor is used. Recorded device observations, synthetic sign-offs.
The only promotion target is a temporary SQLite database with lane=lab.
"""
import sys,json,time,copy,os,tempfile,subprocess as sp,sqlite3,hashlib,datetime
from pathlib import Path
sys.dont_write_bytecode=True
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import rcc as R
sys.path.insert(0,str(R.ROOT/'lab'))
import gpu
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def check(ok,x='test mismatch'):
    if not ok:raise RuntimeError(x)
def store(path,x):path.write_bytes(R.canon(x))
def run(build,dst):
    os.umask(0o077)
    dst.mkdir(mode=0o700,exist_ok=False)
    at=utc();results=[];calls=[];measured=R.ROOT/'evidence'
    old=gpu.measured(measured/'gpu','stale')
    new=gpu.measured(measured/'gpu','point')
    ref=(measured/'contact/device.rom').read_bytes()
    check(len(ref)==4096 and ref==new and old!=new)
    ids=[f'contact:{i}' for i in range(len(ref))]
    rows=[dict(id=i,baseline=int(o==r),candidate=int(n==r)) for i,o,n,r in zip(ids,old,new,ref)]
    keys={k:Ed25519PrivateKey.generate() for k in R.ROLES}
    policy=dict(schema=R.SCOPE,lane='lab',target='lab/contact-image',site=R.sha(b'fixture'),
        stack=R.sha(b'lab only. not a platform quote'),cohort=R.digest(ids),
        keys={k:v.public_key().public_bytes_raw().hex() for k,v in keys.items()},
        limits=dict(skew_ms=5,work_ms=1000,detect_ms=50,cut_ms=10,tail_ms=5),
        initial_side=1,domains=[R.sha(x) for x in [b'fixture-1',b'fixture-2',b'fixture-3']],
        max_age_ms=600000,max_check_ms=15000)
    def sign(body):
        return dict(body=body,signatures={k:v.sign(R.signed_bytes(k,body)).hex() for k,v in keys.items()})
    def cli(*args):
        p=sp.run([sys.executable,'-B',R.ROOT/'gate/rcc.py',*map(str,args)],capture_output=True,timeout=60)
        check(p.returncode in (0,2),('CLI exit',p.returncode,p.stderr[:150]))
        reply=json.loads(p.stdout)
        calls.append([args[0],p.returncode,reply.get('action','N/A')])
        return reply
    def expect(label,why,fn):
        try:fn()
        except R.Hold as e:
            check(str(e)==why,(label,str(e),why));results.append(dict(case=label,observed=why))
            print(label,why,flush=True);return
        raise RuntimeError('unexpected pass '+label)
    with tempfile.TemporaryDirectory(prefix='rcc-lab-') as td:
        tmp=Path(td);state=tmp/'state';files=tmp/'evidence';files.mkdir()
        (tmp/'base').write_bytes(old);(tmp/'candidate').write_bytes(new);store(tmp/'policy',policy)
        (files/'control-case.bin').write_bytes((R.ROOT/'logs/SUMMARY.json').read_bytes())
        (files/'evaluation.bin').write_bytes(R.canon(rows))
        (files/'attestation.bin').write_bytes(b'SYNTHETIC FIXTURE - not external hardware evidence')
        (files/'instrumentation.bin').write_bytes((measured/'gpu/gpu.json').read_bytes())
        brand=cli('init',state,build,tmp/'policy',tmp/'base')
        check(brand['generation']==0 and brand['lane']=='lab')
        q=cli('prepare',state,build,tmp/'candidate')
        check(q['image']==R.sha(new));time.sleep(.025)
        t=R.now()
        body=dict(request=q,map=dict(sources=1,fixed=1,unknown=0,excluded=0,migration=1,next_side=1),
                  domains=policy['domains'],lease=dict(start_ms=t,expiry_ms=t+540000,**policy['limits']),
                  stock=dict(initial=0,inflow=0,drain=2),readout=[0]*5,
                  captured_ms=t,results=rows,artifacts={k:R.file_digest(files/(k+'.bin')) for k in R.ARTS})
        good=sign(body)
        def submit(bundle,data=new):return R.commit(state,build,data,bundle,files)
        def change(field,value):
            b=copy.deepcopy(body);k=field.split('.')
            if len(k)==1:b[k[0]]=value
            else:b[k[0]][k[1]]=value
            return sign(b)
        def held(label,why,fn):
            before=R.status(state,True)
            expect(label,why,fn)
            check(R.status(state,True)==before,label+' touched registry')
        # No mock checker: every test reaching decision uses lean --run.
        for role in R.ROLES:
            bundle=copy.deepcopy(good);del bundle['signatures'][role]
            held('missing-'+role,'BINDING',lambda:submit(bundle))
        bundle=copy.deepcopy(good);bundle['body']['readout'][0]=1
        held('mutate-after-signing','INVALID_SIGNATURE',lambda:submit(bundle))
        held('substitute-bytes','BINDING',lambda:submit(good,new+b'Z'))
        held('wrong-lane','CHALLENGE_MISMATCH',lambda:submit(change('request.lane','review')))
        held('wrong-epoch','CHALLENGE_MISMATCH',lambda:submit(change('request.generation',999)))
        held('wrong-measured-stack','CHALLENGE_MISMATCH',lambda:submit(change('request.stack',R.sha(b'other'))))
        held('missing-trace-slot','OBSERVATION',lambda:submit(change('readout',[0]*4)))
        held('observed-transient','OBSERVATION',lambda:submit(change('readout',[0,1,0,0,0])))
        held('unsafe-floor','AUTHORITY_PATH',lambda:submit(change('map.unknown',8)))
        held('live-handoff','AUTHORITY_PATH',lambda:submit(change('map.migration',8)))
        held('no-drain','UNBOUNDED_TAIL',lambda:submit(change('stock.inflow',3)))
        held('nonzero-but-drainable','RESIDUAL_AT_STOP',lambda:submit(change('stock.initial',1)))
        held('empty-but-new-arrivals','IMMEDIATE_INFLOW',lambda:submit(change('stock.inflow',1)))
        held('duplicate-domain','DOMAIN_BINDING',lambda:submit(change('domains',[policy['domains'][0]]*3)))
        held('excessive-age','MAX_AGE',lambda:submit(change('lease.expiry_ms',t+650000)))
        held('wrong-fixed-limit','LIMITS',lambda:submit(change('lease.cut_ms',9)))
        held('not-started','INSUFFICIENT_LEASE',lambda:submit(change('lease.start_ms',t+420000)))
        held('expired','INSUFFICIENT_LEASE',lambda:submit(change('lease.expiry_ms',t+15)))
        held('cohort-order','COHORT',lambda:submit(change('results',rows[::-1])))
        reg=copy.deepcopy(rows);reg[0].update(baseline=1,candidate=0)
        held('scores-do-not-match-file','EVALUATION_MISMATCH',lambda:submit(change('results',reg)))
        def incorrect_scores(trial):
            p=files/'evaluation.bin'
            try:
                p.write_bytes(R.canon(trial))
                a=dict(body['artifacts'],evaluation=R.digest(trial))
                return submit(sign(dict(body,results=trial,artifacts=a)))
            finally:p.write_bytes(R.canon(rows))
        held('positive-net-with-regression','QUALITY_FLOOR',lambda:incorrect_scores(reg))
        flat=[dict(id=x,baseline=1,candidate=1) for x in ids]
        held('no-improvement','QUALITY_FLOOR',lambda:incorrect_scores(flat))
        att=files/'attestation.bin';prior=att.read_bytes();att.write_bytes(b'different')
        held('changed-evidence','EVIDENCE_DIGEST',lambda:submit(good))
        att.unlink()
        try:submit(good)
        except FileNotFoundError:results.append(dict(case='no-platform-file',observed='FileNotFoundError'))
        else:raise RuntimeError('accepted without file')
        att.write_bytes(prior)
        check(R.status(state,True)==dict(brand,pending=True,bytes=len(old),readback_sha256=R.sha(old)))
        with R.locked(state) as (_,s):before=copy.deepcopy(s)
        # Freeze the actual pre-commit lab state; the request is consumed at commit.
        store(dst/'before.json',before)
        store(tmp/'case.json',good)
        release=cli('commit',state,build,tmp/'candidate',tmp/'case.json',files)
        check(release.get('action')=='STAGE_ONLY',release)
        bits,scores=R.validate(before,good,files)
        wire=R.wire(before,R.sha(new),body,bits,scores,release['decision_ms'])
        check(R.sha(wire)==release['wire'],'actual decision record differs')
        (dst/'wire.txt').write_bytes(wire)
        after=cli('status',state)
        check(after['generation']==1 and after['readback_sha256']==R.sha(new))
        check(release['wins']==3024 and release['regressions']==0)
        held('replay','NO_CHALLENGE',lambda:submit(good))
        # A separate read-only consumer uses the ADOPTED bytes, not the input file.
        db=sqlite3.connect((state/'registry.sqlite').resolve().as_uri()+'?mode=ro',uri=True)
        try:
            active=db.execute('SELECT data FROM objects WHERE digest=?',(after['head'],)).fetchone()[0]
            check(db.execute('SELECT count(*) FROM history').fetchone()[0]==1)
            check(active==ref and len(active)==4096)
            check(sum(bool(i&8) for i in active)==48)
        finally:db.close()
        # Inject a real concurrent administrative transition after the actual
        # Lean pass and before the registry CAS. The checker output is unchanged.
        race=tmp/'race'
        R.init(race,build,policy,old)
        def racecase():
            qr=R.prepare(race,build,new);time.sleep(.025);tr=R.now()
            return sign(dict(body,request=qr,captured_ms=tr,lease=dict(body['lease'],start_ms=tr,expiry_ms=tr+540000)))
        original=R.decide
        for label,op,err in [('cancel-at-commit',R.cancel,'STATE_CHANGED'),('halt-at-commit',R.halt,'HALTED')]:
            bundle=racecase()
            def barrier(b,d):
                result=original(b,d)
                op(race)
                return result
            try:
                R.decide=barrier
                expect(label,err,lambda:R.commit(race,build,new,bundle,files))
            finally:R.decide=original
            check(R.status(race,True)['generation']==0)
        expect('permanent-halt','HALTED',lambda:R.prepare(race,build,new))
        # A rollback to the stored initial digest must fail even if the
        # test signers sign a fresh fictitious passing scorecard for it.
        roll=R.prepare(state,build,old);time.sleep(.025);tr=R.now()
        back=sign(dict(body,request=roll,captured_ms=tr,lease=dict(body['lease'],start_ms=tr,expiry_ms=tr+540000)))
        held('prior-image','ROLLBACK',lambda:submit(back,old))
        R.cancel(state)
        check(R.status(state,True)==after)
        # Leave a public, replayable, signed lab record. Private signing keys
        # are never serialized. Old challenge must not permit later adoption.
        (dst/'lab-case.json').write_bytes(R.canon(good))
        store(dst/'lab-policy.json',policy)
        for k in R.ARTS:(dst/(k+'.bin')).write_bytes((files/(k+'.bin')).read_bytes())
        report=dict(origin='SYNTHETIC_SIGNED_LAB_USING_RECORDED_TABLES',physical_certification=False,
                    start=at,end=utc(),decisions=results,cli=calls,release=release,after=after,
                    consumer={'source':'separate SQLite read-only handle','bytes':len(active),
                      'all_rows_equal_reference':active==ref,'observed_fire_bits':48},
                    public_claim='No real frontier weights or field attestations used.')
        (dst/'results.json').write_text(json.dumps(report,indent=2)+'\n')
        print('REGISTRY: 1 bounded staging commit, %d denials, 4096/4096 readback matches'%len(results))
if __name__=='__main__':run(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
