"""Disposable laboratory test only. No external client, API or arbitrary
operation. The loopback socket connects only our own endpoints; its listener
is closed before the first test message. No localhost server survives."""
import os,sys,subprocess as sp,json,time,tempfile,platform,sqlite3,socket,datetime,select
from contextlib import contextmanager
from pathlib import Path
from scenarios import POLL,RECOVER,COMMIT,tobytes,vectors
from matrix import check,dump,sha
from router import advance,event,initial,decode,read_reference

ROOT=Path(__file__).resolve().parent
sources=('sender.py','tool.py','host.py','router.py','matrix.py','scenarios.py')
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def loop():
    link=socket.socket(socket.AF_INET,socket.SOCK_STREAM);link.settimeout(8)
    with socket.socket(socket.AF_INET,socket.SOCK_STREAM) as s:
        s.settimeout(8);s.bind(('127.0.0.1',0));s.listen(1);addr=s.getsockname()
        link.connect(addr)
        receiver,peer=s.accept()
        check(peer==link.getsockname() and receiver.getsockname()==addr and peer[0]=='127.0.0.1','peer')
    receiver.settimeout(8)
    return link,receiver
@contextmanager
def process(exe,wd,child):
    p=sp.Popen([exe,'-I','-B',ROOT/child],cwd=wd,env={'PATH':'/usr/bin:/bin','PYTHONDONTWRITEBYTECODE':'1'},stdin=sp.PIPE,stdout=sp.PIPE,stderr=sp.PIPE,bufsize=0)
    try:
        def tx(data):
            check(p.stdin.write(data)==len(data))
            check(select.select([p.stdout],[],[],10)[0],'unresponsive fixture')
            x=p.stdout.readline(200);check(x.endswith(b'\n'),'missing result')
            return x
        yield tx
        p.stdin.close();check(p.wait(timeout=10)==0 and p.stdout.read()==b'','child status')
    finally:
        if p.poll() is None:p.kill();p.wait()
def persisted(f):
    return sqlite3.connect(f.resolve().as_uri()+'?mode=rw',uri=True)
def live(out):
    os.umask(0o077);out.mkdir(mode=0o700,exist_ok=False)
    meta=dict(start=utc(),platform=sys.platform,machine=platform.machine(),python=platform.python_version(),scope='DISPOSABLE_TEST_ONLY',
              sources={s:sha((ROOT/s).read_bytes()) for s in sources})
    with tempfile.TemporaryDirectory(prefix='rcc-sink-') as td:
        wd=Path(td);f=wd/'owner.sqlite'
        db=sqlite3.connect(str(f))
        db.executescript('CREATE TABLE ledger(id INTEGER PRIMARY KEY, frame INTEGER, state TEXT);')
        replies=[];seq=[];file=[];wire=[];ack=[];reopened=0
        tic=time.monotonic_ns()
        sock,peer=loop()
        with sock,peer,peer.makefile('rb') as inbox, process(sys.executable,wd,'tool.py') as tool,process(sys.executable,wd,'sender.py') as agent,process(sys.executable,wd,'sender.py') as delegate, (wd/'record.csv').open('xb',buffering=0) as local:
            for original in vectors():
                g,i,t,cmd=original[:4]
                item=original
                if i==0:s=initial()
                if cmd==POLL:
                    blob=tobytes([original[9:18]])
                    reply=agent(blob)
                    if original[12]==12:reply=delegate(reply)
                    check(blob==reply,'queue item changed on transport')
                    item=(*original[:9],*decode(reply)[0],*original[18:])
                s,ok,delivery=advance(s,item)
                seq.append(event(item,s,ok,delivery))
                # Controlled checkpoint at each recovery. No outstanding send
                # is permitted in this serial driver at a checkpoint.
                if cmd==RECOVER:
                    db.execute('INSERT OR REPLACE INTO ledger VALUES (?,?,?)',(g,i,json.dumps(s)))
                    db.commit();db.close();db=persisted(f)
                    saved=db.execute('SELECT frame,state FROM ledger WHERE id=?',(g,)).fetchone()
                    check(saved[0]==i and tuple(json.loads(saved[1]))==s)
                    s=tuple(json.loads(saved[1]));reopened+=1
                if not delivery[0]:continue
                lane=delivery[1];payload=(*item[:3],*delivery[1:]);encoded=tobytes([payload])
                entry=time.monotonic_ns()-tic
                if lane==0:
                    result=tool(encoded);replies.append(result)
                elif lane==1:
                    check(local.write(encoded)==len(encoded));file.append(encoded)
                elif lane==2:
                    sock.sendall(encoded);wire.append(inbox.readline(190))
                    check(wire[-1]==encoded,'input mismatch at TCP receiver')
                else:raise RuntimeError('unknown fixture')
                ack.append([g,i,lane,entry,time.monotonic_ns()-tic])
            os.fsync(local.fileno());sock.shutdown(socket.SHUT_WR);check(inbox.read()==b'','extra bytes')
        db.close()
        check((wd/'record.csv').read_bytes()==b''.join(file))
        for name,data in [('tool',b''.join(replies)),('file',(wd/'record.csv').read_bytes()),('tcp',b''.join(wire)),('state',tobytes(seq))]:
            (out/(name+'.csv')).write_bytes(data)
        (out/'observer.csv').write_bytes(tobytes(ack))
    meta.update(end=utc(),checkpoint_reopens=reopened,
        digest={q.name:sha(q.read_bytes()) for q in out.glob('*.csv')})
    dump(out/'capture.json',meta)
def audit(out,ref):
    log=json.loads((out/'capture.json').read_text())
    check(log['sources']=={s:sha((ROOT/s).read_bytes()) for s in sources})
    for file in ('tcp.csv','file.csv','tool.csv','state.csv','observer.csv'):
        check(log['digest'][file]==sha((out/file).read_bytes()))
    check((out/'state.csv').read_bytes()==ref,'state mismatch')
    observations=decode((out/'observer.csv').read_bytes())
    expected=read_reference(ref)
    check([(g,i,l) for g,i,l,_,_ in observations]==[(x[0],x[1],x[3]) for x in expected],'observer order')
    ticks=[v for r in observations for v in r[-2:]]
    check(ticks==sorted(ticks) and min(ticks)>=0,'observer clock')
    check(log['checkpoint_reopens']==sum(x[3]==RECOVER for x in vectors()))
    counts=[]
    for i,k in enumerate(('tool','file','tcp')):
        records=[x for x in expected if x[3]==i]
        if i==0:records=[(*x,x[9]+x[8]) for x in records]
        check(tobytes(records)==(out/(k+'.csv')).read_bytes(),k+' mismatch')
        counts.append(len(records))
    check(counts==[640,640,640],'missing service')
    return dict(tool=counts[0],file=counts[1],tcp=counts[2],checkpoints=log['checkpoint_reopens'],differences=0)
if __name__=='__main__':live(Path(sys.argv[1]).resolve())
