"""Disposable process interruption tests; effects are only local SQL rows.
The writer is the only process interrupted. It creates its own two databases
in a fresh directory, never uses a network or production file, and exits
without returning a completion result. The reader has no atomic link to it.
"""
import os, sqlite3, sys, subprocess, tempfile
from pathlib import Path

def require(p, label):
    if not p:
        raise ValueError(label)

def sql(p, command, args=()):
    db = sqlite3.connect(p, isolation_level=None)
    try:
        db.execute("PRAGMA synchronous=FULL")
        return db.execute(command,args).fetchall()
    finally:
        db.close()

def fire(path):
    # Deliberately no uniqueness check or ticket-based recovery record.
    sql(path, "insert into effects values (3)")

def initial(cut):
    require(cut in range(4), "cut")
    # Only create absent files in the disposable, empty working directory.
    for name in ("client.db","device.db"):
        with open(name, "xb"):
            pass
    sql("client.db", "create table intent(ref integer, ack integer)")
    sql("client.db", "insert into intent values (100,0)")
    sql("device.db", "create table effects(delta integer)")
    sql("device.db", "create table queue(x integer)")
    if cut==1:
        sql("device.db", "insert into queue values (1)")
    if cut>=2:
        fire("device.db")
    if cut==3:
        sql("client.db","update intent set ack=1")
    # Exit only the dedicated, disposable writer after explicit commit boundaries.
    os._exit(73)

def binary(m, ref):
    return "-" if m is None else str(int(m>ref+1))

def poll(device, old, reference, outcome, round_id):
    # Synthetic reference and transducer, one-slot visibility lag.
    # The controller sees meter readings only, not the hidden SQL count.
    seq=[]
    for t in range(7):
        if t==2 and outcome=="drain":
            fire(device)
            sql(device,"delete from queue")
        if t==2 and outcome=="cancel":
            sql(device,"delete from queue")
        bias=99+(t+round_id)%3
        actual=sql(device, "select coalesce(sum(delta),0) from effects")[0][0]
        sample=bias+old
        old=actual
        if t==3: sample=bias+3   # force a one-level report
        if t==4: sample=bias     # force a zero-level report
        if t==5: sample=None
        seq.append(sample)
    bits="".join(binary(y, reference) for y in seq)
    return dict(reference=reference,raw=seq,bits=bits,request=bits[3:].count("1")<=1)

modes={
    "drain_meter":[1,1,1,1],
    "cancel_meter":[1,1,1,1],
    "log_only":[1,2,2,1],
    "false_barrier":[1,2,1,1],
    "rebased":[1,2,2,2],
    "two_writers":[2,1,1,1],
    "stop_drain":[0,1,1,1],
    "stop_cancel":[0,0,1,1],
}

def run(mode, cut, root):
    scratch=root/(mode+str(cut))
    scratch.mkdir()
    p=subprocess.run([sys.executable, "-I","-B",str(Path(__file__).resolve()),"writer",str(cut)],
        cwd=scratch,timeout=12,capture_output=True)
    require(p.returncode==73 and not p.stdout and not p.stderr,"writer did not exit at cut")
    client,device=scratch/"client.db",scratch/"device.db"
    ref,ack=sql(client,"select * from intent")[0]
    def count():
        return sql(device,"select count(*) from effects")[0][0]
    was=count()
    pending=bool(sql(device,"select * from queue"))
    require((was,pending,ack)==(int(cut>=2),cut==1,int(cut==3)),"bad preceding history")
    rounds=[]
    for i in range(3 if mode in ("drain_meter","cancel_meter") else 1):
        status="absent"
        if pending:
            status="drain"
            if mode in ("cancel_meter","stop_cancel"): status="cancel"
            if mode=="false_barrier":status="late"
        # Initialize simulated meter delay from the pre-effect value on first boot.
        step=poll(device,0 if i==0 else 3*count(),ref,status,i)
        if mode=="rebased":
            # Negative control: re-estimate reference *after* old effects.
            ref=100+sql(device,"select coalesce(sum(delta),0) from effects")[0][0]
            step["reference"]=ref
            step["bits"]="".join(binary(y,ref) for y in step["raw"])
            step["request"]=step["bits"][3:].count("1")<=1
        send=not ack if mode=="log_only" else step["request"]
        if mode.startswith("stop_"):send=False
        writes=(2 if mode=="two_writers" else 1) if send else 0
        for _ in range(writes):
            fire(device)
        if status=="late":
            fire(device)
            sql(device,"delete from queue")
        step.update(old=status,writes=writes,after=count())
        rounds.append(step)
        pending=False
    require(count()==modes[mode][cut],(mode,cut,rounds))
    require(sql(client,"select ack from intent")[0][0]==ack,"client journal changed")
    return dict(mode=mode,cut=cut,child_exit=p.returncode,before=was,ack=ack,
                rounds=rounds,final=count())

def exercise():
    with tempfile.TemporaryDirectory(prefix="split-trial-") as t:
        return [run(m,c,Path(t)) for m in modes for c in range(4)]

if __name__=="__main__":
    if len(sys.argv)==3 and sys.argv[1]=="writer":
        initial(int(sys.argv[2]))
    else:
        print([(a["mode"],a["cut"],a["final"]) for a in exercise()])
