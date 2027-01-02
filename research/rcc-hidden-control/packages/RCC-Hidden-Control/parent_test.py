"""Replay a finite protocol against an isolated, separately authored Python worker.
Only synthetic single-byte inputs; no authorization material or live actuators.
"""
from collections import deque,Counter
from pathlib import Path
from itertools import product
from concurrent.futures import ThreadPoolExecutor
import csv,os,sys,subprocess,json,tempfile

here=Path(__file__).resolve().parent
def check(x,msg):
    if not x:raise ValueError(msg)

def table(out):
    rows=list(csv.reader((out/'wire.csv').read_text().splitlines()))[1:]
    M={};states={};seen=set()
    for row in rows:
        x,g,p,i,a,j,r,y,h,q,b,k,s,t=map(int,row)
        check((a,j,r,y)==(b,k,s,t) and (x,i) not in M,'Lean sides or row key')
        check((g,p)==states.setdefault(x,(g,p)) and (h,q)==states.setdefault(y,(h,q)),'decoding')
        check(g^h==r and j+r<=1,'version change')
        m=bytes([33]) if j else (b'B' if h else b'A') if r else b''
        M[x,i]=(y+16*a+32*j+64*r,m)
        seen.add((g,p,i,a,j,r,h,q))
    check(set(M)==set(product(range(12),range(16))) and len(seen)==192,'coverage')
    check(set(states)==set(range(12)) and set(states.values())==set(product(range(2),range(6))),'bijection')
    return M,states

def paths(M,x):
    todo=deque([x]);u={x:b''}
    while todo:
        c=todo.popleft()
        for a in range(16):
            y=M[c,a][0]&15
            if y not in u:
                u[y]=u[c]+bytes([a])
                todo.append(y)
    check(len(u)==12,'not strongly connected')
    return u

def consume(fd):
    with os.fdopen(fd,'rb') as r:return r.read()

def run(tmp,word,mode):
    r,w=os.pipe()
    with ThreadPoolExecutor(max_workers=1) as pool:
        io=pool.submit(consume,r)
        try:
            p=subprocess.Popen([sys.executable,'-I','-B','-S',str(here/'original.py'),mode,str(w)],
                 cwd=tmp,pass_fds=(w,),env={'LC_ALL':'C'},stdin=subprocess.PIPE,
                 stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        finally:os.close(w)
        try:ack,err=p.communicate(word,timeout=45)
        except subprocess.TimeoutExpired:
            p.kill();p.communicate();raise
        actual=io.result()
    check(p.returncode==0 and not err and len(ack)==len(word),('worker',mode,err[:180]))
    lines=actual.split(b'.')
    check(len(lines)==1+len(ack) and lines[-1]==b'',('frame',mode))
    return ack,lines[:-1],actual

def replay(tmp,M,word,mode,keep=None):
    ack,events,raw=run(tmp,word,mode)
    if keep is not None:
        keep.append(dict(input=word.hex(),status=ack.hex(),pipe=raw.decode('ascii')))
    x=0
    for index,i in enumerate(word):
        b,p=M[x,i];a,e=ack[index],events[index]
        if a!=b or p!=e:
            return dict(length=index+1,input=word[:index+1].hex(),state=x,
                        expected=[b,p.decode()],observed=[a,e.decode()])
        x=a&15
    return None

def canonical(tmp,M,dist,mode,keep=None):
    for x,i in sorted(M):
        h=replay(tmp,M,dist[0][x]+bytes([i]),mode,keep)
        if h:return h
    return None

def tour(M,dist):
    word=bytearray();u=0
    for x,i,j in product(range(12),range(16),range(16)):
        word.extend(dist[u][x]);word.extend([i,j])
        u=M[M[x,i][0]&15,j][0]&15
    return bytes(word)

