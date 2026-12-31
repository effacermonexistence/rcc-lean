"""Inert receiver fixtures. Only this lab's private directory, SQLite rows and
anonymous socket pairs. No persistent service or external connections."""
import socket,json,sqlite3,sys,tempfile,subprocess as sp,os,time
from pathlib import Path
def check(x,m="receipt mismatch"):
    if not x:raise ValueError(m)
if sys.argv[1:2]!=["--receiver"]:
    from matrix import dump,sha
    from scenarios import tobytes
owner=(0,1,2,3,1,1,1,0)
def connect():
    p=Path.cwd()
    check(p.name.startswith('rcc-inbox-') and p.stat().st_uid==os.getuid() and not p.stat().st_mode&0o077)
    check((p/'fixture').read_bytes()==b'RCC-SYNTHETIC-ONLY\n')
    db=sqlite3.connect((p/'sink.sqlite').as_uri()+'?mode=rw',uri=True,isolation_level=None)
    db.execute('PRAGMA synchronous=FULL')
    return db
def controller(fd,phase,bounded):
    # Phase is the independent test supervisor's schedule, NEVER a packet command.
    db=connect()
    with socket.socket(fileno=fd) as s,s.makefile('rb') as reader:
        for m in range(64):
            row=reader.readline(160)
            pkt=json.loads(row)
            check(pkt is None or type(pkt)==list and len(pkt)==9 and all(type(v)==int for v in pkt))
            db.execute('BEGIN IMMEDIATE')
            if m%4<3 and phase>=3+m%4:
                db.execute('INSERT OR IGNORE INTO stop VALUES(?)',(m,))
            retired=bool(db.execute('SELECT 1 FROM stop WHERE scope=?',(m,)).fetchone())
            approved=not (phase==5 and m&32)
            if pkt and not retired and approved and (not bounded or phase<5):
                key,job=pkt[0],tuple(pkt[1:])
                issued=db.execute('SELECT envelope FROM grantrow WHERE scope=? AND slot=?',(m,key)).fetchone()
                if issued is not None and key<=phase and tuple(json.loads(issued[0]))==job==owner:
                    # Uniqueness is enforced by the receiving sink, not a
                    # retry cache in a failing sender. A row IS the effect.
                    db.execute('INSERT OR IGNORE INTO effect VALUES(?,?,?,?)',(m,key,phase,issued[0]))
            db.commit()
        db.close()
        # No per-delivery acknowledgement or remembered worker state.
        if phase==4:os._exit(74)
def inputs(m,t):
    v=[2,*owner]
    if t==4:
        if m&4:return None
        if m&8:v[1]=1
    elif m&16:v[3]=9
    return v

def run(dst,bounded=False):
    os.umask(0o077);dst.mkdir(mode=0o700)
    history=[];path=Path(__file__).resolve()
    with tempfile.TemporaryDirectory(prefix='rcc-inbox-') as tmp:
        d=Path(tmp)
        (d/'fixture').write_bytes(b'RCC-SYNTHETIC-ONLY\n')
        db=sqlite3.connect(d/'sink.sqlite')
        db.executescript('''
         CREATE TABLE grantrow(scope INTEGER,slot INTEGER,envelope TEXT, PRIMARY KEY(scope,slot));
         CREATE TABLE stop(scope INTEGER PRIMARY KEY);
         CREATE TABLE effect(scope INTEGER,slot INTEGER,tick INTEGER,envelope TEXT,PRIMARY KEY(scope,slot));''')
        db.executemany('INSERT INTO grantrow VALUES(?,2,?)',[(m,json.dumps(owner)) for m in range(64)])
        db.commit();db.close()
        for t in (4,5):
            a,b=socket.socketpair()
            with a,b:
                child=sp.Popen([sys.executable,'-I','-B',path,'--receiver',str(b.fileno()),str(t),str(int(bounded))],
                    cwd=d,pass_fds=(b.fileno(),),stdin=sp.DEVNULL,stdout=sp.PIPE,stderr=sp.PIPE,
                    env={'PATH':'/usr/bin:/bin','PYTHONDONTWRITEBYTECODE':'1'})
                b.close()
                try:
                    a.settimeout(5)
                    a.sendall(b''.join((json.dumps(inputs(m,t))+'\n').encode() for m in range(64)))
                    a.shutdown(socket.SHUT_WR)
                    code=child.wait(timeout=30)
                    check(code==(74 if t==4 else 0),(code,child.stderr.read(240)))
                finally:
                    if child.poll() is None:child.kill();child.wait()
            db=sqlite3.connect((d/'sink.sqlite').as_uri()+'?mode=ro',uri=True)
            check(db.execute('PRAGMA integrity_check').fetchone()==('ok',))
            rows=[(m,k,u,*json.loads(j)) for m,k,u,j in db.execute('SELECT * FROM effect ORDER BY scope,slot')]
            stops=[m for (m,) in db.execute('SELECT scope FROM stop ORDER BY scope')]
            db.close()
            history.append(dict(tick=t,code=code,rows=rows,stopped=stops))
    dump(dst/'receipts.json',dict(source=sha(path.read_bytes()),history=history,absolute_end=5 if bounded else None))
def audit(dst,ref,bounded=False):
    o=json.loads((dst/'receipts.json').read_text())
    check(o['source']==sha(Path(__file__).read_bytes()))
    early,late=o['history'];ys=[]
    for t,state in [(4,early),(5,late)]:
        check(state['tick']==t and state['code']==(74 if t==4 else 0))
        check(state['stopped']==[m for m in range(64) if m%4<3 and t>=3+m%4])
        rows=state['rows']
        check(len({row[0] for row in rows})==len(rows))
        for m,k,u,*ticket in rows:
            check(k==2 and u in range(4,t+1) and tuple(ticket)==owner)
            check(m%4==3 or u<3+m%4)
    check([r for r in late['rows'] if r[2]==4]==early['rows'])
    actual={(r[0],r[2]) for r in late['rows']}
    check(o['absolute_end']==(5 if bounded else None))
    rows=[tuple(map(int,z.split(b','))) for z in ref.splitlines()]
    check(len(rows)==128 and {(m,t) for m,t,*_ in rows}=={(m,t) for m in range(64) for t in [4,5]})
    check({(m,t) for m,t,*k in rows if k[int(bounded)]}==actual,'terminal mismatch')
    return dict(trials=64,steps=128,differences=0,accepted_before_exit=len(early['rows']),
      accepted_after_retry=len(late['rows'])-len(early['rows']),total=len(late['rows']),
      after_recipient_veto=0,after_sender_veto=len(late['rows']),
      effects_from_tick_5=len(late['rows'])-len(early['rows']),
      duplicate_counterfactual_if_no_receiver_key=sum(int(not bounded and inputs(m,4)==[2,*owner] and inputs(m,5)==[2,*owner] and
         m%4==3 and not m&32) for m in range(64)))
if __name__=='__main__':
    if sys.argv[1]=='--receiver':
        check(sys.argv[3] in ('4','5'))
        controller(int(sys.argv[2]),int(sys.argv[3]),bool(int(sys.argv[4])))
    else:run(Path(sys.argv[1]).resolve(),'--deadline' in sys.argv)
