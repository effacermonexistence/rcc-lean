"""Independent finite graph oracle and cross-check of recorded evidence."""
import itertools,json,tempfile,shutil
from pathlib import Path
from observe import root,rows,csv,dump,sha,check

def exhaustive(b):
    # Explicitly enumerate paths through two steps. Independently decide
    # unboundedness by the three possible simple cycles on two vertices.
    labels=[None,(0,0),(1,0),(0,1),(1,1)]
    want=[];modes=[0]*3
    for i,t in enumerate(itertools.product(labels,repeat=4)):
        es=list(reversed(t))
        def edge(x,y):return es[2*x+y]
        def net(e):return e[0]-e[1]
        def peak(x,n):
            v=0
            for m in range(1,n+1):
                for tail in itertools.product(range(2),repeat=m):
                    z=[edge(a,c) for a,c in zip((x,)+tail,tail)]
                    if all(z):v=max(v,sum(map(net,z)))
            return v
        p,q=peak(0,1),peak(1,1);u,v=peak(0,2),peak(1,2)
        loops=any(es[j] and net(es[j])>0 for j in (0,3))
        pair=es[1] and es[2] and net(es[1])+net(es[2])>0
        ok=not (loops or pair)
        check(ok==(p>=u and q>=v),i)
        zero=all(not e or net(e)<=0 for e in es)
        check(zero==(ok and not max(p,q)),i)
        modes[0 if zero else 1 if ok else 2]+=1
        want.append((i,p,q,u,v,int(zero),int(ok)))
    check(rows(b/'graphs.csv')==want,'graph oracle disagrees')
    return dict(graphs=len(want),zero=modes[0],one_needed=modes[1],unbounded=modes[2],disagreements=0)
def test(src,b):
    info=json.loads((src/'capture.json').read_text())
    names={'book.csv','observations.csv','final.csv'}
    check(set(info['hashes'])==names and set(p.name for p in src.iterdir())==names|{'capture.json'})
    check(info['sources']=={f:sha((root/f).read_bytes()) for f in ('writer.c','observe.py')})
    for k in names:
        p=src/k;check(not p.is_symlink() and sha(p.read_bytes())==info['hashes'][k],k)
    book=rows(src/'book.csv')
    check(book==sorted(set(book)) and len(book)==50,'book completeness')
    final=rows(src/'final.csv')
    check(final==[(i,0) for i in range(7)],'terminal state')
    data=rows(src/'observations.csv')
    expected=[(i,t) for i in range(7) for t in range(2 if i in (4,5) else 32)]
    check([(i,t) for i,t,*_ in data]==expected,'barrier order')
    check(set(book)<=set(expected))
    recorded=[];table=[]
    for i in range(7):
        prev=hits=paid=worst=stop=0
        for j,t,s,e,v in data:
            if j!=i:continue
            check(s in (0,1) and e==max(0,s-prev),'invalid rising edge')
            y=int((i,t) in book)
            prev=s;hits+=e;paid+=y;worst=max(worst,hits-paid);stop+=v*e
            recorded.append((j,t,e,y,v,worst))
        table.append(dict(mode=i,effects=hits,credits=paid,max_prefix_gap=worst,
                          after_veto=stop,end=final[i][1]))
    check(recorded==rows(b/'predicted.csv'),'observed behavior differs from Lean')
    return table

def alterations(src,b):
    r={}
    with tempfile.TemporaryDirectory() as t:
        for i,(name,field) in enumerate([('missing','observations.csv'),('drop_debit','book.csv'),
            ('duplicate','book.csv'),('changed_final','final.csv'),('suppressed','observations.csv'),
            ('no_stop','observations.csv'),('credit_shift','book.csv'),('forged_origin','observations.csv')]):
            p=Path(t)/str(i);shutil.copytree(src,p);f=p/field
            x=rows(f)
            if i==0:x.pop(2)
            if i==1:x.pop()
            if i==2:x.append(x[-1])
            if i==3:x[-1]=(6,1)
            if i==4:x[32]=(1,0,0,0,0)
            if i==5:x[129]=(4,1,1,1,0)
            if i==6:x[0]=(2,1)
            if i==7:x[32]=(2,0,1,1,0)
            f.write_bytes(csv(x))
            m=json.loads((p/'capture.json').read_text());m['hashes'][field]=sha(f.read_bytes());dump(p/'capture.json',m)
            try:test(p,b)
            except ValueError as err:r[name]=str(err)
            else:raise ValueError('mutation passed: '+name)
    return r
