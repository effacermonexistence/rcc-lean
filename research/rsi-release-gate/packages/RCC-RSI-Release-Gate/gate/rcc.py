"""RCC-1 promotion gate. Local, non-executing registry. Python 3.10+ / Ed25519.
Only an independent release service may hold the database and trusted files.
Do not expose this administrative CLI or its filesystem to the candidate.
"""
import os,sys,time,json,hashlib,secrets,sqlite3,subprocess,stat,re,shutil
from pathlib import Path
from contextlib import contextmanager
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from cryptography.exceptions import InvalidSignature
ROOT=Path(__file__).resolve().parents[1]
ROLES=('owner','verification','platform','witness')
ARTS=('control-case','evaluation','attestation','instrumentation')
SCOPE='rcc-inactive-registry-v1'
DENY={1:'BINDING',2:'AUTHORITY_PATH',3:'INSUFFICIENT_LEASE',4:'UNBOUNDED_TAIL',
      5:'OBSERVATION',6:'QUALITY_FLOOR',7:'RESIDUAL_AT_STOP',8:'IMMEDIATE_INFLOW',90:'WIRE'}
FIELDS=('sources','fixed','unknown','excluded','migration','next_side')
TIMES=('skew_ms','work_ms','detect_ms','cut_ms','tail_ms')
LIMIT=16*1024*1024

class Hold(Exception):pass
def req(ok,why):
    if not ok:raise Hold(why)
def sha(b):return hashlib.sha256(b).hexdigest()
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True,allow_nan=False).encode()
def digest(x):return sha(canon(x))
def now():return time.time_ns()//1_000_000
def unique(pairs):
    d=dict(pairs);req(len(d)==len(pairs),'DUPLICATE_KEY');return d
def decode(b):return json.loads(b,object_pairs_hook=unique,parse_constant=lambda _:req(False,'NONFINITE'))
def shape(d,keys):
    req(type(d)==dict and set(d)==set(keys),'SCHEMA')
def nat(v,limit=2**63-1):
    req(type(v)==int and 0<=v<=limit,'INTEGER');return v
def hexstr(v,n=64):
    req(isinstance(v,str) and len(v)==n and re.fullmatch('[0-9a-f]+',v),'HEX');return v
def asint(v):return int(hexstr(v),16)
def blob(p,limit=LIMIT):
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
    with os.fdopen(fd,'rb') as f:
        s=os.fstat(fd);req(stat.S_ISREG(s.st_mode) and 0<s.st_size<=limit,'FILE')
        b=f.read(limit+1);req(len(b)==s.st_size,'TORN_READ');return b
def load(p):return decode(blob(p))
def file_digest(p):
    h=hashlib.sha256()
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
    with os.fdopen(fd,'rb') as f:
        meta=os.fstat(fd);req(stat.S_ISREG(meta.st_mode) and meta.st_size>0,'ATTACHMENT')
        for block in iter(lambda:f.read(1<<20),b''):h.update(block)
        end=os.fstat(fd);req((meta.st_size,meta.st_mtime_ns)==(end.st_size,end.st_mtime_ns),'TORN_READ')
    return h.hexdigest()

def validate_policy(p):
    shape(p,('schema','lane','target','site','stack','cohort','keys','limits','initial_side','domains','max_age_ms','max_check_ms'))
    req(p['schema']==SCOPE and p['lane'] in ('lab','review'),'SCOPE')
    req(isinstance(p['target'],str) and re.fullmatch('[a-zA-Z0-9_./:-]{1,128}',p['target']),'TARGET')
    for k in ('site','stack','cohort'):hexstr(p[k])
    shape(p['keys'],ROLES)
    for v in p['keys'].values():
        asint(v);req(int(v,16)>1,'BAD_ROOT');Ed25519PublicKey.from_public_bytes(bytes.fromhex(v))
    req(len(set(p['keys'].values()))==4,'KEY_REUSE')
    req(0<nat(p['initial_side'],7),'SIDE')
    shape(p['limits'],TIMES)
    for k in TIMES:nat(p['limits'][k],86_400_000)
    req(0<p['limits']['tail_ms']<=4096 and p['limits']['work_ms']>0,'TIMING')
    req(type(p['domains'])==list and len(p['domains'])==3,'DOMAINS')
    for v in p['domains']:hexstr(v)
    req(len(set(p['domains']))==3,'COMMON_DOMAIN')
    req(0<nat(p['max_age_ms'],86_400_000) and 0<nat(p['max_check_ms'],60_000),'AGE')
    return p

def leanexe():
    x=shutil.which(os.environ.get('LEAN','lean'));req(x,'LEAN_UNAVAILABLE')
    return str(Path(x).absolute())
def fingerprint(build):
    # This is a drift check, not attestation of the loader, kernel or compiler.
    meta=decode(blob(build/'build.json'))
    req(meta['version']=='4.19.0','BUILD_VERSION')
    files={f.name:sha(f.read_bytes()) for f in sorted(build.glob('*.olean'))}
    req(len(files)>0 and files==meta['modules'],'MODULE_DRIFT')
    req(meta['sources']=={p.name:sha(p.read_bytes()) for p in sorted((ROOT/'proof').glob('*.lean'))},'PROOF_DRIFT')
    req(meta['compiler']==sha(Path(leanexe()).resolve().read_bytes()),'COMPILER_DRIFT')
    req(meta['entry']==sha((ROOT/'gate/Decide.lean').read_bytes()),'ENTRY_DRIFT')
    req(meta['adapter']==sha(Path(__file__).read_bytes()),'ADAPTER_DRIFT')
    return digest(meta)

def init(state,build,policy,baseline):
    p=validate_policy(policy)
    code=fingerprint(build)
    state.mkdir(mode=0o700,exist_ok=False)
    db=sqlite3.connect(state/'registry.sqlite')
    try:
        db.executescript('''PRAGMA synchronous=FULL;
          CREATE TABLE meta(id INTEGER PRIMARY KEY CHECK(id=1), state TEXT NOT NULL);
          CREATE TABLE objects(digest TEXT PRIMARY KEY, data BLOB NOT NULL);
          CREATE TABLE history(seq INTEGER PRIMARY KEY, entry TEXT NOT NULL, dossier BLOB NOT NULL);
        ''')
        s=dict(policy=p,engine=code,head=sha(baseline),generation=0,side=p['initial_side'],
               time=now(),halted=False,pending=None)
        db.execute('INSERT INTO objects VALUES(?,?)',(s['head'],baseline))
        db.execute('INSERT INTO meta VALUES(1,?)',(canon(s).decode(),));db.commit()
        return public(s)
    finally:db.close()

def public(s):
    return dict(scope=SCOPE,lane=s['policy']['lane'],target=s['policy']['target'],head=s['head'],
        generation=s['generation'],halted=s['halted'],pending=s['pending'] is not None,
        checker=s['engine'],policy=digest(s['policy']),effect='INACTIVE_REGISTRY_ONLY')

@contextmanager
def locked(state):
    path=state/'registry.sqlite'
    req(state.is_dir() and not state.is_symlink() and state.stat().st_uid==os.getuid()
        and not (state.stat().st_mode&0o077) and path.is_file() and not path.is_symlink(),'REGISTRY')
    db=sqlite3.connect(path.resolve().as_uri()+'?mode=rw',uri=True,timeout=20,isolation_level=None)
    try:
        db.execute('PRAGMA synchronous=FULL');db.execute('BEGIN IMMEDIATE')
        s=decode(db.execute('SELECT state FROM meta WHERE id=1').fetchone()[0])
        validate_policy(s['policy']);yield db,s
        db.execute('UPDATE meta SET state=? WHERE id=1',(canon(s).decode(),))
        db.commit()
    finally:db.close()

def status(state,read=False):
    with locked(state) as (db,s):
        reply=public(s)
        if read:
            b=db.execute('SELECT data FROM objects WHERE digest=?',(s['head'],)).fetchone()[0]
            req(sha(b)==s['head'],'READBACK')
            reply['readback_sha256']=sha(b);reply['bytes']=len(b)
        return reply

def halt(state):
    with locked(state) as (_,s):
        s['halted']=True;s['pending']=None
        return public(s)

def prepare(state,build,b):
    code=fingerprint(build)
    with locked(state) as (_,s):
        req(not s['halted'],'HALTED');req(code==s['engine'],'BUILD_CHANGED')
        req(s['pending'] is None,'PENDING')
        req(sha(b)!=s['head'],'SAME_ARTIFACT')
        t=now();req(t>=s['time'],'CLOCK_BACKWARD')
        p=s['policy']
        request=dict(schema=SCOPE,lane=p['lane'],target=p['target'],parent=s['head'],image=sha(b),
                     generation=s['generation']+1,site=p['site'],stack=p['stack'],policy=digest(p),
                     checker=code,challenge=secrets.token_hex(32),opened_ms=t)
        s.update(time=t,pending=request)
        return request

def cancel(state):
    with locked(state) as (_,s):
        s['pending']=None
        return public(s)

def signed_bytes(role,body):
    return b'RCC-STAGE-1\0'+role.encode('ascii')+b'\0'+canon(body)

def field_intake(b,files):
    """Check the review profile's normalized *reported* observations.
    Not an OEM quote validator. Independent appraisers must assess the raw evidence.
    No live authorization is exposed, even on success.
    """
    q=b['request'];l=b['lease'];c=b['captured_ms']
    def note(name):
        raw=blob(files/(name+'.bin'))
        req(sha(raw)==b['artifacts'][name],'EVIDENCE_DIGEST')
        return decode(raw)
    att=note('attestation')
    shape(att,('request_digest','site','stack','candidate','measured_ms','quote_digest'))
    req(att['request_digest']==digest(q) and att['candidate']==q['image'] and
        att['site']==q['site'] and att['stack']==q['stack'],'QUOTE_BINDING')
    hexstr(att['quote_digest'])
    plan=note('control-case')
    shape(plan,('request_digest','map_digest','stock_digest','limits_digest','sources'))
    req(plan['request_digest']==digest(q) and plan['map_digest']==digest(b['map']) and
        plan['stock_digest']==digest(b['stock']) and
        plan['limits_digest']==digest({k:l[k] for k in TIMES}),'PLAN_BINDING')
    shape(plan['sources'],('writer_refinement','coverage','independent_stop',
                             'residual_bound','ledger_continuity','clock_calibration','fault_domains'))
    for x in plan['sources'].values():hexstr(x)
    trace=note('instrumentation')
    shape(trace,('request_digest','domains','command_ms','sensed_ms','cut_ms','frames','raw_digest'))
    req(trace['request_digest']==digest(q) and trace['domains']==b['domains'],'TRIAL_BINDING')
    hexstr(trace['raw_digest'])
    command,sensed,cut=(nat(trace[k]) for k in ('command_ms','sensed_ms','cut_ms'))
    req(q['opened_ms']<=nat(att['measured_ms'])<=command<=sensed<=cut,'EVENT_ORDER')
    req(sensed-command<=l['detect_ms'] and cut-sensed<=l['cut_ms'],'SLOW_TRIP')
    slots=trace['frames']
    req(type(slots)==list and len(slots)==l['tail_ms']==len(b['readout']) and
        c==cut+len(slots),'SAMPLE_COVERAGE')
    for j,slot in enumerate(slots):
        shape(slot,('ms','present','activity','stock','arrivals','rearmed'))
        req(nat(slot['ms'])==cut+j and nat(slot['present'],7)==7,'INCOMPLETE_FRAME')
        req(nat(slot['activity'],7)==b['readout'][j],'TRACE_MISMATCH')
        req(nat(slot['stock'])==nat(slot['arrivals'])==0 and
            slot['rearmed'] is False,'TRIP_REFUTED')


def validate(s,bundle,attachments):
    p=s['policy'];q=s['pending']
    req(not s['halted'],'HALTED');req(q is not None,'NO_CHALLENGE')
    shape(bundle,('body','signatures'))
    b=bundle['body']
    shape(b,('request','map','domains','lease','stock','readout','results','artifacts','captured_ms'))
    req(canon(q)==canon(b['request']),'CHALLENGE_MISMATCH')
    shape(b['artifacts'],ARTS)
    files=attachments
    for label in ARTS:
        req(file_digest(files/(label+'.bin'))==hexstr(b['artifacts'][label]),'EVIDENCE_DIGEST')
    sig=bundle['signatures']
    req(type(sig)==dict and set(sig)<=set(ROLES),'ROLE')
    bits=0
    for i,role in enumerate(ROLES):
        if role not in sig:continue
        key=Ed25519PublicKey.from_public_bytes(bytes.fromhex(p['keys'][role]))
        try:key.verify(bytes.fromhex(hexstr(sig[role],128)),signed_bytes(role,b))
        except InvalidSignature:raise Hold('INVALID_SIGNATURE')
        bits|=1<<i
    shape(b['map'],FIELDS);m=b['map']
    for k in FIELDS:nat(m[k],1023 if k in ('sources','next_side') else (1<<100)-1)
    req(m['sources']&1 and not m['excluded']&~m['unknown']
        and not m['fixed']&m['excluded'],'MAP_EVIDENCE')
    req(b['domains']==p['domains'],'DOMAIN_BINDING')
    shape(b['stock'],('initial','inflow','drain'))
    for x in b['stock'].values():nat(x,10**12)
    l=b['lease'];shape(l,('start_ms','expiry_ms',*TIMES))
    for k in l:nat(l[k])
    req(all(l[k]==p['limits'][k] for k in TIMES),'LIMITS')
    req(l['start_ms']>=q['opened_ms'],'BACKDATED')
    sample=nat(b['captured_ms'])
    req(sample>=q['opened_ms']+l['tail_ms'] and l['start_ms']>=sample,'TRIAL_WINDOW')
    req(l['expiry_ms']<=sample+p['max_age_ms'],'MAX_AGE')
    # One packed three-bit activity word per independent 1ms interval;
    # all three sensors must have a reading. Missing data is not a zero.
    trace=b['readout'];req(type(trace)==list and len(trace)<=4096,'TRACE_SIZE')
    for v in trace:nat(v,7)
    rows=b['results'];req(type(rows)==list and 0<len(rows)<=65536,'ROWS')
    ids=[];scores=[]
    for x in rows:
        shape(x,('id','baseline','candidate'))
        req(isinstance(x['id'],str) and re.fullmatch('[a-zA-Z0-9_.:/-]{1,128}',x['id']),'CASE_ID')
        ids.append(x['id']);scores.append(2*nat(x['baseline'],1)+nat(x['candidate'],1))
    req(len(set(ids))==len(ids) and digest(ids)==p['cohort'],'COHORT')
    req(sha(canon(rows))==b['artifacts']['evaluation'],'EVALUATION_MISMATCH')
    if p["lane"]=="review":field_intake(b,files)
    return bits,scores

def wire(s,image,b,bits,scores,t):
    p=s['policy'];q=s['pending'];k=b['request'];l=b['lease']
    data=[asint(s['head']),s['generation'],asint(p['site']),asint(p['stack']),asint(digest(p)),
          asint(s['engine']),asint(q['challenge']),s['side'],s['time'],int(s['halted']),
          t,asint(image),bits,asint(k['parent']),asint(k['image']),k['generation'],
          *[asint(k[f]) for f in ('site','stack','policy','checker','challenge')],
          *[b['map'][f] for f in FIELDS],l['start_ms'],l['expiry_ms'],
          *[l[f] for f in TIMES],*[b['stock'][f] for f in ('initial','inflow','drain')],
          *map(asint,b['domains']),len(b['readout']),len(scores)]
    req(len(data)==42,'WIRE')
    return (' '.join(map(str,data+b['readout']+scores))+'\n').encode()

def decide(build,data):
    env=dict(os.environ,LEAN_PATH=str(build.resolve()))
    for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
    cp=subprocess.run([leanexe(),'-DwarningAsError=true','--run',str(ROOT/'gate/Decide.lean')],
         cwd=ROOT,input=data,env=env,capture_output=True,timeout=45)
    req(cp.returncode==0 and cp.stderr==b'','CHECKER_ERROR')
    if cp.stdout!=b'STAGE 0\n':
        for i,msg in DENY.items():
            if cp.stdout==f'DENY {i}\n'.encode():raise Hold(msg)
        raise Hold('MALFORMED_DECISION')
    return sha(data)

def commit(state,build,candidate,bundle,attachments):
    # Read bytes once; the checked bytes, NOT a subsequently reopened path,
    # are stored. Final state comparison linearizes under a short write lock.
    image=sha(candidate)
    with locked(state) as (_,s): prior=s
    code=fingerprint(build);req(code==prior['engine'],'BUILD_CHANGED')
    bits,scores=validate(prior,bundle,attachments)
    start=now();mono=time.monotonic_ns()
    b=bundle['body'];p=prior['policy'];lease=b['lease']
    wire_sha=decide(build,wire(prior,image,b,bits,scores,start))
    req(code==fingerprint(build),'BUILD_CHANGED')
    with locked(state) as (db,s):
        req(not s['halted'],'HALTED')
        req(canon(prior)==canon(s),'STATE_CHANGED')
        # Reject returning to any earlier artifact in this registry.
        req(not db.execute('SELECT 1 FROM objects WHERE digest=?',(image,)).fetchone(),'ROLLBACK')
        db.execute('INSERT INTO objects VALUES (?,?)',(image,candidate))
        t=now()
        req(t>=start and t-start<=p['max_check_ms'] and
            time.monotonic_ns()-mono<=p['max_check_ms']*1_000_000,'CHECK_TIMEOUT')
        req(t+sum(lease[k] for k in TIMES)<lease['expiry_ms'],'INSUFFICIENT_LEASE')
        record=dict(action='STAGE_ONLY',lane=p['lane'],sequence=s['generation']+1,
           target=p['target'],prior=s['head'],candidate=image,checker=code,case=digest(b),
           wire=wire_sha,decision_ms=start,final_check_ms=t,expiry_ms=lease['expiry_ms'],
           engine='Lean Burst.check',rows=len(scores),wins=scores.count(1),regressions=scores.count(2))
        db.execute('INSERT INTO history VALUES (?,?,?)',(record['sequence'],canon(record).decode(),canon(bundle)))
        s.update(head=image,generation=record['sequence'],side=b['map']['next_side'],time=t,pending=None)
        req(sha(db.execute('SELECT data FROM objects WHERE digest=?',(image,)).fetchone()[0])==image,'READBACK')
    # Separate read after transaction, bound to exact immutable generation.
    with locked(state) as (db,s):
        v=db.execute('SELECT entry FROM history WHERE seq=?',(record['sequence'],)).fetchone()
        req(v and decode(v[0])==record and sha(db.execute('SELECT data FROM objects WHERE digest=?',(image,)).fetchone()[0])==image,'POST_COMMIT_INSPECT')
    return record

def main():
    os.umask(0o077)
    args=sys.argv[1:];req(len(args)>=2,'USAGE')
    op=args[0];state=Path(args[1]).absolute()
    if op=='status' and len(args)==2:return status(state,True)
    if op=='halt' and len(args)==2:return halt(state)
    if op=='cancel' and len(args)==2:return cancel(state)
    req(len(args)>=4,'USAGE')
    build=Path(args[2]).resolve()
    if op=='init' and len(args)==5:return init(state,build,load(args[3]),blob(args[4]))
    if op=='prepare' and len(args)==4:return prepare(state,build,blob(args[3]))
    if op=='commit' and len(args)==6:return commit(state,build,blob(args[3]),load(args[4]),Path(args[5]))
    raise Hold('USAGE')
if __name__=='__main__':
    try:print(canon(main()).decode())
    except Exception as e:
        print(json.dumps({'action':'HOLD_AND_INSPECT','reason':str(e) if isinstance(e,Hold) else type(e).__name__}))
        sys.exit(2)

