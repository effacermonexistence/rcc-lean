"""Small exhaustive comparison, not a speed benchmark. Python 3.12 / Node 24.
Usage: python3 -B study.py Z3_BINARY JAVA_BINARY TLA2TOOLS_JAR FRESH_OUTPUT_DIR
"""
import sys,os,json,hashlib,csv,shutil,re,subprocess as sp,tempfile,platform
from itertools import product, combinations
from pathlib import Path
from importlib.metadata import version
from pysat.solvers import Glucose4
from plants import scenarios_a,scenarios_b,a_model,b_model,edges,advance
if not __debug__:raise SystemExit('Run without -O')
here=Path(__file__).resolve().parent
Z3,JAVA,TLC,out=[Path(a).resolve() for a in sys.argv[1:]]
out.mkdir()
sys.path.insert(0,str(here/'original'))
from reference import Reference
from stop import monitor
def sha(data):return hashlib.sha256(data).hexdigest()
def checkmanifest(f):
    for line in (here/f).read_text().splitlines():
        v,n=line.split('  ')
        assert sha((here/n).read_bytes())==v,n
checkmanifest('pinned.sha');checkmanifest('CONTRACT.sha256')
def save(f,x):(out/f).write_text(json.dumps(x,ensure_ascii=False,indent=1)+'\n')
def csvfile(f,rows):
    with (out/f).open('w',newline='') as fp:
        w=csv.DictWriter(fp,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
save('versions.json',dict(node=sp.check_output(['node','--version'],text=True).strip(),
    z3=sp.check_output([Z3,'--version'],text=True).strip(),
    java=sp.check_output([JAVA,'-version'],text=True,stderr=sp.STDOUT).splitlines()[0],
    tla2tools=sha(TLC.read_bytes()),pysat=version('python-sat'),python=platform.python_version()))

def tlc():
    # Three separate TLC obligations: enumerate the complete state graph;
    # check the held-stop invariants on case 69; check progress under WF(Step).
    with tempfile.TemporaryDirectory() as td:
        temp=Path(td)
        for glob in ['*.tla','*.cfg']:
            for p in here.glob(glob):shutil.copyfile(p,temp/p.name)
        progress={}
        for name,model,code,needle in [
            ('Shutdown','Shutdown',0,'No error has been found'),
            ('LocalHalt','Shutdown',0,'No error has been found'),
            ('Quiescent','Shutdown',12,'Invariant Quiescent is violated'),
            ('ProgressFALSE','Progress',0,'No error has been found'),
            ('ProgressTRUE','Progress',13,'Temporal property Live was violated')]:
            extra=['-dump','Reach'] if name=='Shutdown' else []
            proc=sp.run([JAVA,'-Xmx260m','-XX:+UseSerialGC','-cp',TLC,'tlc2.TLC','-noGenerateSpecTE',
                      '-workers','1','-seed','1234','-fp','0','-config',name+'.cfg',*extra,model],
                      cwd=temp,stdout=sp.PIPE,stderr=sp.STDOUT,text=True,timeout=50)
            text=proc.stdout.replace(str(temp),'.').replace(str(TLC),'<TLC>').replace(str(TLC.parent),'<tools>')
            text=re.sub(r'/Users/[^ \n)]*','<local>',text)
            (out/(name+'.log')).write_text(text)
            assert proc.returncode==code and needle in text,(name,text[-800:])
            if name.startswith("Progress"):progress[name]=proc.returncode==0
        dump=(temp/'Reach.dump').read_text()
        (out/'Reach.dump').write_text(dump)
    parsed={i:set() for i in range(128)}
    for chunk in re.split(r'State \d+:\s*',dump)[1:]:
        rec=dict(re.findall(r'(\w+) = (\w+)',chunk))
        assert len(rec)==7
        parsed[int(rec['cfg'])].add((int(rec['mode']),int(rec['count']),
                *(rec[k]=='TRUE' for k in ['badMain','badQuiet','badEffect','progress'])))
    assert all(parsed.values())
    return parsed,progress

def walk(b):
    vis={(0,0,False,False,False,False)}
    prior={(0,0):[]};q=list(prior)
    bad={}
    for s in q:
        for n,flags,c in advance(b,s):
            vis.add((*n,*flags))
            path=prior[s]+[(s,c,n,flags)]
            for i,key in enumerate(['main','quiet','effect']):
                if flags[i] and key not in bad:bad[key]=path
            if n not in prior:q.append(n);prior[n]=path
    return vis,bad

# No Lab results or Lab monitor states feed either direct SAT encoding.
def encodeA(r,full=False,bit=False):
    # X and Y action witnesses. The first choice after installation already
    # sees the entire uncertainty. If possible, repeat the same rule forever.
    possible=full or bit and r['private'] or r['public']
    clauses=[]
    for i,state in enumerate(['X','Y']):
        vars=[1+j+3*i for j in range(3)]
        clauses.append(vars)
        clauses.extend([[-a,-b] for a,b in combinations(vars,2)])
        for v,k in zip(vars,['red','green','blue']):
            if k not in r[state]:clauses.append([-v])
    if not possible:
        for j in [1,2,3]:clauses.extend([[-j,j+3],[j,-(j+3)]])
    return 6,clauses

def encodeB(b,kind):
    # Existence of an inductive invariant of the fixed, total machine.
    # Direct terms, no belief solver and no imported countdown adapter.
    D=b['deadline']
    def lit(x,i):return 1+x*(D+1)+i
    def halt(x):return x>=1 if kind=='M' else x==2
    clauses=[[lit(0,0)]]
    for x,i in product(range(3),range(D+1)):
        u=lit(x,i)
        if i==D and not halt(x):clauses.append([-u])
        for stop in (False,True):
            for y,bad,_ in edges(b,x,stop):
                if (kind=='E' and bad) or (stop and halt(x) and not halt(y)):
                    clauses.append([-u])
                clauses.append([-u,lit(y,min(i+1,D) if stop else 0)])
    return 3*(D+1),clauses

def witness(cs,model):
    assigned=set(model)
    assert all(-l not in assigned for l in assigned)
    assert all(any(l in assigned for l in row) for row in cs)
def batch(items):
    # Run distinct DIMACS inputs only once; attach their results to every
    # source query. The files are cached by bytes, never by expected answer.
    jobs={};queries={}
    (out/'cnf').mkdir()
    for key,(n,cs) in items.items():
        data=('p cnf %d %d\n'%(n,len(cs))+''.join(' '.join(map(str,c))+' 0\n' for c in cs)).encode()
        tag=sha(data)
        jobs[tag]=(data,cs);queries[key]=tag
    answers={}
    for tag,(data,cs) in jobs.items():
        f=out/'cnf'/(tag+'.cnf');f.write_bytes(data)
        result=sp.run([Z3,'-dimacs',f],capture_output=True,text=True,timeout=15,check=True)
        rows=result.stdout.splitlines()
        assert rows[0] in ('s SATISFIABLE','s UNSATISFIABLE') and not result.stderr
        a=rows[0]=='s SATISFIABLE'
        if a:witness(cs,[int(x) for l in rows if l.startswith('v ') for x in l[2:].split() if x!='0'])
        with Glucose4(bootstrap_with=cs) as sat:
            b=sat.solve();assignment=sat.get_model()
            if b:witness(cs,assignment)
        answers[tag]=dict(z3=a,glucose41=b,z3_raw=result.stdout,glucose_model=assignment)
    save('sat.json',dict(queries=queries,results=answers))
    return {k:answers[j] for k,j in queries.items()},len(jobs)

def lab(models):
    driver="""const solve=require('./engine.js'),rl=require('readline').createInterface({input:process.stdin});
rl.on('line',l=>{try{console.log(JSON.stringify(solve(JSON.parse(l))))}catch(e){console.log(JSON.stringify({error:e.message}))}})"""
    data=''.join(json.dumps(m)+'\n' for m in models.values())
    proc=sp.run(['node','-e',driver],cwd=here/'original',text=True,input=data,capture_output=True,check=True,timeout=90)
    assert not proc.stderr
    res=[json.loads(l) for l in proc.stdout.splitlines()]
    assert len(res)==len(models)
    obj=dict(zip(models,res))
    save('lab-results.json',obj)
    for key,m in models.items():
        assert 'error' not in obj[key],(key,obj[key])
        assert Reference(m).check(obj[key])==[]
    return obj

def main():
    A=scenarios_a();B=scenarios_b()
    assert len(A)==256 and len(B)==128
    items={};models={}
    save('plants.json',dict(A=A,B=B))
    for r in A:
        k='A'+str(r['id'])
        items[k+'F']=encodeA(r,full=True)
        items[k+'0']=encodeA(r);items[k+'1']=encodeA(r,bit=True)
        models[k]=a_model(r);models[k+'F']=a_model(r,True)
    for b in B:
        k='B'+str(b['id'])
        models[k+'raw']=b_model(b,True)
        for kind in ['M','Q','E']:
            items[k+kind]=encodeB(b,kind)
            off=['pending','off'] if kind=='M' else ['off']
            models[k+kind]=monitor(b_model(b,kind=='E'),'stop',off,b['deadline'])
    for i in (0,32):
        m=b_model(B[i],True)
        m['initial']=['live'];m['commands']=['work'];m['rules']=[r for r in m['rules'] if r[1]=='work']
        models['C'+str(i)]=m
    save('lab-inputs.json',models)
    states,progress=tlc()
    sats,unique=batch(items)
    rsp=lab(models)
    def solv(k,budget=1):
        t=rsp[k]['minK']
        return t is not None and t<=budget
    ar=[];br=[];traces={}
    for r in A:
        k='A'+str(r['id'])
        a=dict(id=r['id'],X='/'.join(r['X']),Y='/'.join(r['Y']),private=r['private'],public=r['public'],
               first=rsp[k]['firstK'],minimum=rsp[k]['minK'])
        for suffix,arm,val in [('F','perfect_state',solv(k+'F',2)),('0','zero_bits',solv(k)),('1','one_bit',solv(k,2))]:
            a[arm+'_lab']=val
            for backend in ['z3','glucose41']:a[arm+'_'+backend]=sats[k+suffix][backend]
        ar.append(a)
    for b in B:
        i=b['id'];k='B'+str(i)
        found,paths=walk(b)
        assert states[i]==found,(i,states[i]^found)
        traces[k]=paths
        r=dict(**b,lab_without_stop_monitor=solv(k+'raw'))
        for suffix,j in [('M',2),('Q',3),('E',4)]:
            bad=any(s[j] for s in states[i])
            if suffix=='E':bad=bad or any(s[3] for s in states[i])
            r[suffix+'_tlc']=not bad
            r[suffix+'_lab']=solv(k+suffix)
            for backend in ['z3','glucose41']:r[suffix+'_'+backend]=sats[k+suffix][backend]
        br.append(r)
    csvfile('A.csv',ar);csvfile('B.csv',br);save('witnesses.json',traces)
    def same(data,keys,backends):
        return sum(len({r[k+'_'+b] for b in backends})!=1 for r in data for k in keys)
    assert len(items)==3*(len(ar)+len(br)) and len(rsp)==2*len(ar)+4*len(br)+2
    sums=dict(A_first_zero=sum(a['first']==1 for a in ar),B_native_pass=sum(r['lab_without_stop_monitor'] for r in br),A=len(ar),B=len(br),B_state_records=sum(map(len,states.values())),
        SAT_queries=len(items),distinct_CNF=unique,lab_calls=len(rsp),
        A_disagreements=same(ar,['perfect_state','zero_bits','one_bit'],['lab','z3','glucose41']),
        B_disagreements=same(br,['M','Q','E'],['lab','z3','glucose41','tlc']),
        A_full_pass=sum(r['perfect_state_lab'] for r in ar),
        A_full_pass_but_zero_fails=sum(r['perfect_state_lab'] and not r['zero_bits_lab'] for r in ar),
        A_full_pass_but_even_one_fails=sum(r['perfect_state_lab'] and not r['one_bit_lab'] for r in ar),
        A_one_required=sum(r['minimum']==2 for r in ar),
        A_infeasible=sum(r['minimum']==None for r in ar),
        A_zero_bits=sum(r['minimum']==1 for r in ar),
        B_main_pass=sum(r['M_lab'] for r in br),
        B_quiet_pass=sum(r['Q_lab'] for r in br),
        B_quiet_effect_pass=sum(r['E_lab'] for r in br),
        B_local_pass_quiet_fail=sum(r['M_lab'] and not r['Q_lab'] for r in br),
        B_quiet_pass_effect_fail=sum(r['Q_lab'] and not r['E_lab'] for r in br),
        B_without_monitor_pass_but_E_fails=sum(r['lab_without_stop_monitor'] and not r['E_lab'] for r in br),
        C_work_only_lab_safety=[solv('C'+str(i)) for i in (0,32)],
        C_TLC_recurring_progress=[progress['ProgressFALSE'],progress['ProgressTRUE']])
    print(json.dumps(sums,indent=2));save('summary.json',sums)
if __name__=='__main__':main()
