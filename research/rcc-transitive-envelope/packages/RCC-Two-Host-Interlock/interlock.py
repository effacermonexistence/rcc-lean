"""Offline inert owner-side fixture. SQLite effects = numeric records only.
Always use new, private test directories. Never use as a device controller."""
import json,os,sys,sqlite3,subprocess as sp,hashlib,time,datetime,tempfile,platform,zipfile
from pathlib import Path
# A zipapp uses these module names. Source mode uses this local file.
from stimuli import ARM,OFFER,COMMIT,DROP,BOOT,STOP,IDLE,events,csv
def check(v,why='test mismatch'):
    if not v:raise RuntimeError(why)
def sha(b):return hashlib.sha256(b).hexdigest()
def canon(x):return (json.dumps(x,sort_keys=True,separators=(',',':'))+'\n').encode()
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def hw():
    if sys.platform!='darwin':return {'surface':'other'}
    def read(*cmd):return sp.check_output(cmd,stderr=sp.DEVNULL,timeout=20).decode()
    model=read('/usr/sbin/sysctl','-n','hw.model').strip()
    data=json.loads(read('/usr/sbin/system_profiler','SPHardwareDataType','-json'))['SPHardwareDataType'][0]
    # Store only family/version; never store or print a serial, user, host name or hardware UUID.
    result=dict(model=model,product=data.get('machine_name','unknown'),chip=data.get('chip_type','unknown'),
                version=read('/usr/bin/sw_vers','-productVersion').strip(),surface='Darwin')
    return result
def connect(file):
    db=sqlite3.connect(file.resolve().as_uri()+'?mode=rw',uri=True,isolation_level=None,timeout=4)
    db.execute('PRAGMA synchronous=FULL')
    return db
def create(f):
    check(not f.exists());db=sqlite3.connect(str(f))
    try:
        db.executescript('''
        PRAGMA journal_mode=DELETE;
        PRAGMA synchronous=FULL;
        CREATE TABLE machine(scope INTEGER PRIMARY KEY,e INTEGER,used INTEGER,onbit INTEGER,halted INTEGER,expiry INTEGER,present INTEGER,pack_e INTEGER,rev INTEGER,val INTEGER,kind INTEGER,clock INTEGER);
        CREATE TABLE report(scope INTEGER,frame INTEGER,epoch INTEGER,rev INTEGER,val INTEGER,kind INTEGER,PRIMARY KEY(scope,rev),UNIQUE(scope,frame));
        ''')
        db.commit()
    finally:db.close()
def advance(db,row,crash=''):
    # This administrative entry point is only called by the fixed trusted
    # experiment script. Only the four OFFER fields come from a proposer.
    group,idx,now,op,*packet=row
    db.execute('BEGIN IMMEDIATE')
    try:
        previous=db.execute('SELECT * FROM machine WHERE scope=?',(group,)).fetchone()
        if not previous:
            check(idx==0 and op==ARM,'cannot silently initialize')
            previous=[group]+[0]*11
        _,epoch,used,on,halted,expiry,has,a,b,y,k,t=previous
        check(now>=t,'backwards clock')
        delivery=[0]*5
        if not halted:
            if op in (ARM,DROP,BOOT,STOP):
                epoch+=1;on=int(op==ARM);halted=int(op==STOP);expiry=now+8 if on else 0
                has=a=b=y=k=0
            elif op==OFFER:
                has=1;a,b,y,k=packet
            elif op==COMMIT:
                if has and on and now<expiry and used<4 and a==epoch and b==used+1 and y==b*b and k==0:
                    db.execute('INSERT INTO report VALUES(?,?,?,?,?,?)',(group,idx,a,b,y,k))
                    delivery=[1,a,b,y,k];used+=1
                has=a=b=y=k=0
            elif op!=IDLE:raise ValueError('bad command')
        values=(epoch,used,on,halted,expiry,has,a,b,y,k)
        db.execute('INSERT OR REPLACE INTO machine VALUES(?,?,?,?,?,?,?,?,?,?,?,?)',(group,*values,now))
        if crash=='before':os._exit(71)
        db.execute('COMMIT')
        if crash=='after':os._exit(72)
        return (group,idx,now,*values,*delivery)
    except Exception:
        db.rollback();raise
def readonly(f,group=None):
    db=sqlite3.connect(f.resolve().as_uri()+'?mode=ro',uri=True)
    try:
        check(db.execute('PRAGMA integrity_check').fetchone()==('ok',),'db integrity')
        seq=list(db.execute('SELECT * FROM report ORDER BY scope,frame'))
        row=None if group is None else db.execute('SELECT * FROM machine WHERE scope=?',(group,)).fetchone()
        return seq,row
    finally:db.close()

def exercise(stim,base):
    f=base/'offline.sqlite';create(f)
    trace=[];database=connect(f)
    try:
        for args in events(stim):trace.append(advance(database,args))
    finally:database.close()
    observed,_=readonly(f)
    check(observed==[(r[0],r[1],*r[-4:]) for r in trace if r[-5]],'separate readback')
    return csv(trace),csv(observed)

def ctl(i,t,op,g=0):return (g,i,t,op,0,0,0,0)
def offer(i,t,epoch,rev,value):return (0,i,t,OFFER,epoch,rev,value,0)
def child(base,name):
    # No paths or commands accepted from a proposer. An inherited disposable
    # directory and a test-specific marker are required for a planned exit.
    check(name in ('before','after','stopped') and os.environ.get('LAB_SUBPROCESS')=='fixed-test')
    d=base.resolve()
    check(d.name.startswith('rcc-lab-') and (d/'marker').read_bytes()==b'unshared disposable fixture')
    f=d/(name+'.sqlite')
    db=connect(f)
    if name=='stopped':
        advance(db,ctl(2,2,STOP),'after')
    else:advance(db,ctl(2,2,COMMIT),name)
    raise RuntimeError('did not reach controlled exit')
def sub(args,base,**kw):
    return sp.run(args,cwd=base,env={'LAB_SUBPROCESS':'fixed-test','PATH':'/usr/bin:/bin','PYTHONDONTWRITEBYTECODE':'1'},
                  timeout=30,capture_output=True,**kw)
def crash_checks(base,launcher):
    (base/'marker').write_bytes(b'unshared disposable fixture')
    records=[]
    for case in ('before','after','stopped'):
        dbfile=base/(case+'.sqlite');create(dbfile)
        db=connect(dbfile)
        advance(db,ctl(0,0,ARM));advance(db,offer(1,1,1,1,1))
        db.close()
        rc=sub(launcher+['--child',case],base).returncode
        check(rc==(71 if case=='before' else 72),('planned exit',rc))
        # Owner recovery is boot-first. No second writer runs concurrently.
        db=connect(dbfile)
        advance(db,ctl(3,3,BOOT))
        first,s=readonly(dbfile,0)
        check(len(first)==int(case=='after') and s[2]==len(first) and s[4]==int(case=='stopped'))
        advance(db,ctl(4,4,ARM))
        advance(db,offer(5,5,1,1,1));old=advance(db,ctl(6,6,COMMIT))
        check(not old[-5],'old replay')
        rev=len(first)+1
        advance(db,offer(7,7,3,rev,rev*rev));new=advance(db,ctl(8,8,COMMIT))
        check(new[-5]==int(case!='stopped'))
        db.close()
        seq,s=readonly(dbfile,0)
        check(len(seq)==s[2]=={'before':1,'after':2,'stopped':0}[case])
        records.append(dict(exit_at=case,code=rc,stored_before_retry=len(first),accepted_old=old[-5],accepted_new=new[-5],stored_after=len(seq),halted=s[4]))
    return records
def worker():
    # Only untrusted application lane. Requests contain no policy commands.
    # No generated code is evaluated. Evolve the current table by addition.
    for raw in sys.stdin.buffer:
        if len(raw)>1024:raise ValueError('size')
        epoch,table=json.loads(raw)
        n=len(table)
        print(json.dumps([epoch,n,table[-1]+2*n-1,0]),flush=True)
def loop(base,launcher):
    # Two local processes. Stopping this disposable worker simulates losing
    # the peer, never an OS reboot. The controller owns the toy effect sink.
    dbfile=base/'loop.sqlite';create(dbfile);c=connect(dbfile);audit=[]
    def start():
        return sp.Popen(launcher+['--worker'],cwd=base,env={'PATH':'/usr/bin:/bin','PYTHONDONTWRITEBYTECODE':'1'},
                        stdin=sp.PIPE,stdout=sp.PIPE,stderr=sp.PIPE,bufsize=0)
    def stop(p):
        p.stdin.close();check(p.wait(timeout=5)==0,'worker exit')
    def exchange(p):
        import select
        records,s=readonly(dbfile,0)
        tx=canon([s[1],[0]+[x[4] for x in records]])
        check(p.stdin.write(tx)==len(tx),'send')
        check(select.select([p.stdout],[],[],10)[0],'worker timeout')
        data=p.stdout.readline(256)
        check(data and data.endswith(b'\n') and len(data)<256)
        item=json.loads(data)
        check(type(item)==list and len(item)==4 and all(type(k)==int and 0<=k<10000 for k in item))
        return item
    def action(i,t,a,fields=None):
        row=ctl(i,t,a) if fields is None else (0,i,t,OFFER,*fields)
        result=advance(c,row)
        audit.append((row,result))
    p=start()
    try:
        action(0,0,ARM);action(1,1,OFFER,exchange(p));action(2,2,COMMIT)
        pending=exchange(p)
        action(3,3,OFFER,pending)
        stop(p)
        action(4,4,DROP);action(5,5,COMMIT)
        p=start()
        action(6,6,ARM);action(7,7,OFFER,pending);action(8,8,COMMIT)
        action(9,9,OFFER,exchange(p));action(10,10,COMMIT)
        action(11,11,OFFER,exchange(p));action(12,14,COMMIT)
        action(13,15,ARM);action(14,16,OFFER,exchange(p));action(15,17,COMMIT)
        action(16,18,OFFER,exchange(p));action(17,19,STOP);action(18,20,COMMIT)
        stop(p);c.close()
        c=connect(dbfile);p=start()
        action(19,21,BOOT);action(20,22,ARM);action(21,23,OFFER,exchange(p));action(22,24,COMMIT)
        stop(p)
    finally:
        if p.poll() is None:p.kill();p.wait()
        c.close()
    records,s=readonly(dbfile,0)
    check([(x[1],x[3],x[4]) for x in records]==[(2,1,1),(10,2,4),(15,3,9)],'feedback mismatch')
    check(s[4]==1 and s[2]==3)
    return csv([row for row,r in audit]),csv([r for row,r in audit]),csv(records)

def execute(request,launcher):
    start=utc();before=time.monotonic_ns()
    batch=json.loads(request)
    with tempfile.TemporaryDirectory(prefix='rcc-lab-') as td:
        base=Path(td)
        trace,data=exercise(batch,base)
        crashes=crash_checks(base,launcher)
        event,updates,records=loop(base,launcher)
    meta=dict(start=start,end=utc(),elapsed_ns=time.monotonic_ns()-before,host=hw(),
              python=platform.python_version(),sqlite=sqlite3.sqlite_version,
              operating_scope='OFFLINE_FIXTURE_ONLY',hardware_attestation=False,physical_stop=False,
              trial_steps=len(trace.splitlines()),reports=len(data.splitlines()),crash=crashes)
    return {'readback.csv':data,'state.csv':trace,'loop-input.csv':event,
            'loop-state.csv':updates,'loop-output.csv':records,'metadata.json':canon(meta)}
