"""Independent enumeration plus disposable SQLite recovery controls; no remote endpoints."""
from pathlib import Path
import csv,json,hashlib,itertools,tempfile,sqlite3,functools
def require(x,msg='mismatch'):
    if not x:raise ValueError(msg)
def digest(x):return hashlib.sha256(x).hexdigest()
def save(p,x):
    with p.open('x') as f:json.dump(x,f,sort_keys=True,indent=2);f.write('\n')
def read(p):
    with p.open() as f:
        for row in csv.reader(f):yield tuple(map(int,row))
def masks(n,k):return [x for x in range(1<<n) if x.bit_count()<=k]
@functools.lru_cache(None)
def panels(n,k,x,truth):
    # Generate by choosing which healthy locations to flip plus
    # arbitrary reports in the erased positions, not by applying a threshold.
    ref=((1<<n)-1) if truth else 0
    bad=[a for a in masks(n,k) if not a&x]
    wild=[w for w in range(1<<n) if w|x==x]
    return frozenset(ref^f^w for f in bad for w in wild)
def channel(n,a,b,h):
    table=[(panels(n,a,x,True),panels(n,b,x,False)) for x in masks(n,h)]
    v=all(good.isdisjoint(bad) for good,bad in table)
    m=set().union(*(t[0] for t in table)).isdisjoint(set().union(*(t[1] for t in table)))
    return int(v),int(m)
def tags(code):
    seq=[code//4**i%4 for i in range(4)]
    obs=[(seq[i%4],1<<i if i<4 else 0) for i in range(5)]
    yes={(t,p) for t,x in obs for p in panels(4,1,x,True)}
    no={(t,p) for t,x in obs for p in panels(4,1,x,False)}
    return code,*seq,int(not (yes&no))
def coloring(n,h):
    # Maximal loss sets suffice because the smaller sets can
    # borrow the label of ANY superset without adding a new collision.
    names=[x for x in masks(n,h) if x.bit_count()==h]
    def collides(x,y):
        return bool(panels(n,1,x,True)&panels(n,1,y,False) or
                    panels(n,1,y,True)&panels(n,1,x,False))
    if any(collides(x,x) for x in names):
        return dict(n=n,H=h,minimum=None)
    adj=[{j for j,y in enumerate(names) if i!=j and collides(x,y)} for i,x in enumerate(names)]
    def search(labels,k):
        i=len(labels)
        if i==len(names):return labels
        forbidden={labels[j] for j in adj[i] if j<i}
        for c in range(min(k,max(labels,default=-1)+2)):
            if c in forbidden:continue
            res=search(labels+[c],k)
            if res is not None:return res
        return None
    for k in range(1,len(names)+1):
        labels=search([],k)
        if labels is None:continue
        code={x:labels[next(i for i,y in enumerate(names) if x|y==y)] for x in masks(n,h)}
        require(all(code[x]!=code[y] or not collides(x,y) for x in code for y in code))
        return dict(n=n,H=h,minimum=k,masks={format(x,'0%db'%n):code[x] for x in code})
    raise ValueError('no coloring')
def trials(b,out):
    i=0
    for n,a,c,h in itertools.product(range(9),range(4),range(4),range(4)):
        i+=1
        if i==1:rows=read(b/'channels.csv')
        require(next(rows)==(n,a,c,h,*channel(n,a,c,h)),('channel',n,a,c,h))
    require(next(rows,None)==None and i==576)
    t=[tags(j) for j in range(256)]
    require(t==list(read(b/'tags.csv')) and sum(x[-1] for x in t)==24)
    palette=[coloring(n,h) for h in (1,2) for n in range(3,8)]
    save(out/'palette.json',palette)
    cases=0;orders=read(b/'sessions.csv')
    for j in range(6**5):
        letters=[j//(6**t)%6 for t in range(5)]
        row=[]
        for key in range(2):
            horizon=next((i for i,a in enumerate(letters) if a==3+key),5)
            paid=int(any(a==key or (key==0 and a==5) for a in letters[:horizon]))
            row.append((paid,paid*int(horizon==5),int(horizon<5)))
        expected=(j,)+tuple(v for group in zip(*row) for v in group)
        require(next(orders)==expected,('stream',j))
        cases+=1
    require(next(orders,None)==None and cases==7776)
    return dict(panels=i,decisions=2*i,tag_maps=len(t),working_maps=sum(x[-1] for x in t),
                histories=cases,other_sizes=[(p['n'],p['H'],p['minimum']) for p in palette],disagreements=0)

def branch(out):
    # A=0, B=1. The first edge may pay B. The second pays A
    # exactly on the branch where B was not paid. Each observation
    # reports whether "B live" agrees with "A paid".
    outcomes=[]
    for hidden in [False,True]:
        before={0,1};p1={1} if hidden else set()
        middle=before-p1;p2=set() if hidden else {0}
        after=middle-p2
        signals=[(1 in before)==(0 in p1),(1 in middle)==(0 in p2)]
        outcomes.append(dict(first_pays_B=hidden,middle=sorted(middle),paid2=sorted(p2),
                             after=sorted(after),signals=signals))
    union1=set().union(*(r['middle'] for r in outcomes))
    union2=set().union(*(r['after'] for r in outcomes))
    naive=set().union(*(r['after'] for r in outcomes if set(r['middle'])==union1))
    require(naive=={1} and union2=={0,1} and all(r['signals']==[False,True] for r in outcomes))
    lifted=set().union(*(r['after'] for r in outcomes if set(r['middle'])<=union1))
    require(lifted==union2)
    save(out/'counterexample.json' ,dict(branches=outcomes,reused_upper=sorted(naive),subset_upper=sorted(lifted),history_upper=sorted(union2)))
    return dict(reused_upper=sorted(naive),history_upper=sorted(union2))

def transaction(out):
    # The measured "effect" is exactly a committed local insert.
    # Close outstanding transactions without commit at selected boundaries.
    # This does not model a power loss or an external device.
    results=[]
    with tempfile.TemporaryDirectory(prefix='rcc-sink-') as tmp:
        for mode in ('atomic','effect_first','mark_first'):
            for cut in range(4):
                p=Path(tmp)/(mode+str(cut)+'.db')
                def conn():
                    db=sqlite3.connect(p,isolation_level=None)
                    db.execute('PRAGMA synchronous=FULL')
                    return db
                db=conn()
                db.executescript('CREATE TABLE seen(k TEXT PRIMARY KEY);CREATE TABLE outputs(k TEXT);')
                def attempt(db,cut):
                    db.execute('BEGIN IMMEDIATE')
                    if db.execute("SELECT COUNT(*) FROM seen WHERE k='ticket'").fetchone()[0]:
                        db.commit();return
                    if cut==0:return
                    commands=["INSERT INTO outputs VALUES('ticket')","INSERT INTO seen VALUES('ticket')"]
                    if mode=='mark_first':commands.reverse()
                    db.execute(commands[0])
                    if mode!='atomic':db.commit()
                    if cut==1:return
                    if mode!='atomic':db.execute('BEGIN IMMEDIATE')
                    db.execute(commands[1])
                    if cut==2:return
                    db.commit()
                attempt(db,cut);db.close()
                def readback():
                    db=conn()
                    try:return [db.execute('SELECT COUNT(*) FROM '+k).fetchone()[0] for k in ('outputs','seen')]
                    finally:db.close()
                state=readback()
                for _ in range(3):
                    db=conn();attempt(db,3);db.close()
                final=readback()
                should=2 if mode=='effect_first' and cut in (1,2) else 0 if mode=='mark_first' and cut in (1,2) else 1
                require(final==[should,1],(mode,cut,final))
                results.append(dict(mode=mode,cut=cut,reopen=state,after_three_retries=final))
    save(out/'transaction.json',results)
    return dict(cases=len(results),atomic=[r['after_three_retries'][0] for r in results[:4]],
                effect_first=[r['after_three_retries'][0] for r in results[4:8]],
                mark_first=[r['after_three_retries'][0] for r in results[8:]])
def verify(b,out):
    r={'grid':trials(b,out),'observation':branch(out),'local_db':transaction(out)}
    save(out/'summary.json',r)
    return r
