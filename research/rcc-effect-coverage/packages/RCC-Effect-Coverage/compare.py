"""Independent, finite checks. No real actions, deployment decisions or solver dependencies."""
from pathlib import Path
from itertools import product
import json,shutil,tempfile
import lab
from lab import check, bitset, dump, readcsv, sha

RULES=((3,12),(17,34),(52,),(9,6),(48,),())
names=['conforming','extra_left','source_alias','unlisted','overreport','nonmonotone',
       'duplicate','restore_only','extra_credit']
def target(x):
    return [int(any(x & clause == clause for clause in clauses)) for clauses in RULES]
def effects(j,x):
    z=target(x)
    if j in (2,3) and x&36==36:z[0]=1
    if j in (4,5) and z[1]:z[0]=1
    if j in (6,7) and x&48==48:z[5]=1
    if j in (8,9):z[2]=0
    if j in (10,11) and x==1:z[5]=1
    if j in (12,13):z[0]*=2
    if j==15 and x&4:z[5]=1
    if j>=16 and x&1:z[4]=1
    return z

def rising(z):
    return all(all(a<=b for a,b in zip(z[x],z[y])) for x in z for y in z if x&y==x)
def boundary(d):
    # Brute force all strict comparable pairs; supports arbitrary natural counts.
    up=set();low=set()
    for x,v in d.items():
        for i,n in enumerate(v):
            if all(z[i]>n for y,z in d.items() if x!=y and x&y==x):up.add(x)
            if n and all(z[i]<n for y,z in d.items() if x!=y and x&y==y):low.add(x)
    return up,up|low

def finite():
    # Exhaustive monotone, single-bit tables on four inputs (16 rows).
    edges=[(i,i|1<<k) for i in range(16) for k in range(4) if not i>>k&1]
    maps=[f for f in range(65536) if all(not f>>i&1 or f>>j&1 for i,j in edges)]
    check(len(maps)==168)
    witnesses=0
    for d in maps:
        u=sum(1<<x for x in range(16) if not d>>x&1 and all(d>>j&1 for i,j in edges if i==x))
        l=sum(1<<x for x in range(16) if d>>x&1 and all(not d>>i&1 for i,j in edges if j==x))
        for actual in maps:
            check(bool(actual&~d)==bool(actual&u))
            check((actual!=d)==bool((actual^d)&(l|u)))
        for x in range(16):
            check(((d^1<<x) in maps)==bool((l|u)>>x&1))
            witnesses+=int((l|u)>>x&1)
    triples=0;isolation=0;valid=0
    for rows in product(range(8),repeat=3):
        obs=[sum(1<<k for k,x in enumerate(rows) if a&x) for a in range(8)]
        forall=True
        for d in range(8):
            sep=all(any(row>>i&1 and not row&d for row in rows)
                    for i in range(3) if not d>>i&1)
            valid+=sep
            sound=True
            for a in range(8):
                if a&~d and not obs[a]&~obs[d]:sound=False
                triples+=1
            check(sep==sound)
            forall &= sound
        check(forall==all(1<<i in rows for i in range(3)))
        isolation+=forall
    distinct=0
    for h,f,g in product(range(16),repeat=3):
        collision=any(not log&~g and not (h&~f)&~log for log in range(16))
        check(collision==(not h&~(f|g)));distinct+=not collision
    # All 3-valued monotone functions on the 3-bit cube. Check each
    # purportedly necessary row by a singleton change of the count.
    tri=[f for f in product(range(3),repeat=8)
         if all(f[x]<=f[x|1<<k] for x in range(8) for k in range(3))]
    flips=0
    for f in tri:
        u,b=boundary({x:[v] for x,v in enumerate(f)})
        for a in tri:
            check(any(m>n for m,n in zip(a,f))==any(a[x]>f[x] for x in u))
            check((a!=f)==any(a[x]!=f[x] for x in b))
        for x in b:
            y=list(f);y[x]+=1 if x in u else -1
            # No cap on actual Nat counts: the perturbed value may be 3.
            check(rising({i:[v] for i,v in enumerate(y)}))
            flips+=1
    check(triples==32768 and isolation==6)
    return dict(boolean_tables=len(maps),boolean_pairs=len(maps)**2,one_cell_witnesses=witnesses,
        source_grid=triples,source_fixed_valid=valid,source_uniform_valid=isolation,
        fault_triples=4096,fault_separated=distinct,count_tables=len(tri),count_pairs=len(tri)**2,
        count_witnesses=flips,disagreements=0)

def profile(data,b,log):
    d={x:target(x) for x in range(64)}
    u,v=boundary(d)
    check(len(u)==13 and len(v)==21 and rising(d))
    masks={x:bitset(d[x]) for x in d}
    check(readcsv(b/'plan.csv')==[(x,masks[x],int(x in u),int(x in v)) for x in d])
    check(readcsv(b/'prior.csv')==[(x,int(x in (23,24,30,31)),0,int(bool(x&23))) for x in range(32)])
    check((b/'capture.csv').read_bytes()==lab.serialize(data))
    out=[];info=[];caps=[]
    for j,r in enumerate(data['census']):
        check(r=={x:effects(j,x) for x in d},('C vs reference',j))
        actual={x:bitset(vv) for x,vv in r.items()}
        extra=[x for x in d if actual[x]&~masks[x]]
        deficit=[x for x in d if masks[x]&~actual[x]]
        over=[x for x in d if any(a>c for a,c in zip(r[x],d[x]))]
        under=[x for x in d if any(a<c for a,c in zip(r[x],d[x]))]
        union=[x for x in d if (bool(actual[x]&3),actual[x]>>2)!=(bool(masks[x]&3),masks[x]>>2)]
        ok0=not u.intersection(extra)
        ok1=not v.intersection(extra+deficit)
        tag=rising({x:[int(bool(t)) for t in row] for x,row in r.items()})
        cnt=rising(r)
        if tag:check((ok0,ok1)==(not extra,not(extra or deficit)))
        if cnt:check((not u.intersection(over),not v.intersection(over+under))==
                     (not over,not(over or under)))
        if j in (4,5):check(extra and not union)
        if j in (10,11):check(not tag and not cnt and extra==[1] and ok0 and ok1)
        if j in (12,13):check(not extra and over and u.intersection(over))
        out.append(tuple(map(int,(j,ok0,ok1,not extra,not(extra or deficit),tag))))
        caps.append(tuple(map(int,(j,not u.intersection(over),not v.intersection(over+under),
                                 not over,not(over or under),cnt))))
        info.append(dict(id=j,variant=names[j//2],restored=bool(j%2),
              extra=extra,absent=deficit,over_budget=over,shortfall=under,aggregate_diff=union,
              mono_presence=tag,mono_count=cnt,counts=[r[x] for x in d],
              reduced_upper=ok0,reduced_exact=ok1,count_upper=not u.intersection(over),
              count_exact=not v.intersection(over+under)))
    check(readcsv(b/'outcomes.csv')==out,'Lean vs Python')
    check(readcsv(b/'count-decisions.csv')==caps,'Lean vs Python counts')
    check(readcsv(b/'counts.csv')==[(j,x,*r[x]) for j,r in enumerate(data['census']) for x in range(64)])
    check(not info[14]['extra'] and len(info[15]['extra'])==32)
    raw=[len([1 for row in data[n][0].values() if row[5]]) for n in ('old_clean','old_omitted','old_reduced')]
    check(raw==[0,30,4])
    probes=0
    # Explicit adversary for EVERY mandatory input, under the SAME six-label contract.
    witnesses=[]
    for x in sorted(v):
        for k in range(6):
            if (not d[x][k])!=(x in u):continue
            alt={i:row.copy() for i,row in d.items()}
            alt[x][k]^=1
            if rising(alt):
                witnesses.append(dict(input=x,label=k,altered=alt[x][k],original=d[x][k]))
                probes+=1;break
    check(probes==21)
    dump(log/'profiles.json',dict(declaration=list(masks.values()),upper=sorted(u),exact=sorted(v),
             profiles=info,necessity_witnesses=witnesses))
    return dict(variants=18,prior_extra=raw,prior_basis=sorted(data['old_reduced'][0]),
           full_rows=64*18,reduced_rows=(len(u)+len(v))*18,prior_rows=68,
           rows_per_panel=64*18+(len(u)+len(v))*18+68,
           writes_per_panel=sum(sum(row) for tab in data.values() for r in tab for row in r.values()),
           upper=len(u),exact=len(v),mandatory_witnesses=probes,
           extra_cases_per_variant=[len(r['extra']) for r in info],
           count_excess_per_variant=[len(r['over_budget']) for r in info],
           outside_assumptions=[r['id'] for r in info if not r['mono_presence']],
           disagreement_with_lean=0)
def tamper(src,b):
    results={}
    for name in ('missing_file','unexpected_file','unaudited_channel','mask_change','wrong_input',
                 'duplicate_with_rehash','alias_with_rehash','drop_with_rehash'):
        with tempfile.TemporaryDirectory() as t:
            tmp=Path(t);p=tmp/'copy';shutil.copytree(src,p)
            record=p/'capture.json';m=json.loads(record.read_text())
            tab=p/'census';dst=tab/'extra';h=m['cases']['census']['hashes']
            if name=='missing_file':dst.unlink()
            if name=='unexpected_file':(tab/'unknown').write_text('0,0\n')
            if name=='unaudited_channel':(tab/'unknown').write_text('0,0\n');h['unknown']=sha((tab/'unknown').read_bytes())
            if name=='mask_change':m['cases']['negative']['inputs'].pop()
            if name=='wrong_input':dst.write_bytes(dst.read_bytes()+b'0,64\n');h['extra']=sha(dst.read_bytes())
            if name=='duplicate_with_rehash':
                (tab/'left').write_bytes((tab/'left').read_bytes()+b'0,3\n')
                h['left']=sha((tab/'left').read_bytes())
            if name=='alias_with_rehash':
                f=tab/'right';f.write_bytes(f.read_bytes()+b'0,7\n');h['right']=sha(f.read_bytes())
            if name=='drop_with_rehash':
                dst.write_bytes(dst.read_bytes().replace(b'10,1\n',b''));h['extra']=sha(dst.read_bytes())
            dump(record,m)
            try:profile(lab.audit(p,b),b,tmp)
            except ValueError as err:results[name]=str(err)
            else:raise ValueError('accepted altered reference: '+name)
    return results

