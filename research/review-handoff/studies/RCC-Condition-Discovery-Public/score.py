from pathlib import Path
import csv,sys,json,subprocess,hashlib
from collections import defaultdict,Counter
from predict import runlab,load,dump
def sha(b):return hashlib.sha256(b).hexdigest()
for mf in ['SOURCES.sha256','FROZEN.sha256','LOCKED.sha256']:
    for l in Path(mf).read_text().splitlines():
        k,n=l.split('  ');assert sha(Path(n).read_bytes())==k,n
out=Path('scores');out.mkdir()
def tab(n,data):
    with (out/n).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=data[0].keys());w.writeheader();w.writerows(data)
def confusion(y,p):
    tp,fn,fp,tn=[sum((a,b)==(i,j) for a,b in zip(y,p)) for i,j in [(1,1),(1,0),(0,1),(0,0)]]
    return dict(TP=tp,FP=fp,FN=fn,TN=tn,precision=round(tp/(tp+fp),4) if tp+fp else None,recall=round(tp/(tp+fn),4) if tp+fn else None)
def ambiguity(group):
    return sum(min(Counter(g)[True],Counter(g)[False]) for g in group.values())
def witness(m,change,w):
    a,z=map(int,change[0].split('/'))
    x=m['start']
    for i,steps in enumerate([w['prefix'],w['suffix']]):
        if i:assert x==w['start']
        for j,u,y in steps:
            assert j==x and y in m['edges'][u][x]
            if i or change[1]=='repeat':assert u==a
            x=y
    assert x==w['end']
    act=lambda x:any(v and (z>>i)&1 for i,v in enumerate(m['values'][x]))
    if change[1]=='clear':assert len(w['suffix'])==change[2] and act(x)
    elif change[1]=='lock':assert len(w['suffix'])==1 and not act(w['start']) and act(x)
    else:assert x==w['start'] and w['suffix'] and all(not act(y) for _,_,y in w['suffix'])
native=load('pred/native.json')
raw=load('table/lab.json');names=load('table/lab-key.json')
orig=runlab({k:load('models/'+p) for k,p in names.items()});dump(out/'original.json',orig)
lab=[];groups=defaultdict(list)
for k,n in names.items():
    h=sha(json.dumps(raw[k],sort_keys=True).encode())
    ok=orig[k]['minK']!=None
    lab.append(dict(name=n,raw_sha256=h,original=orig[k]['minK'],neutral=native[k]['minK']))
    groups[h].append(ok)
tab('old.csv',lab)
E=[r['E_lab']=='False' for r in csv.DictReader(open('src/B.csv'))]
plus=[e or bool(i&32) for i,e in enumerate(E)]
truth=load('table/key.json');answers=load('pred/plant.json');Z=load('solver/SMT.json')
rows=defaultdict(dict);keys={};checked=0;nc=0;by={};unseen=0;canon={}
for k,old,g in load('table/plants.json'):
    meta=truth[k];i=meta['row'];arm=meta['arm'];a=answers[k];sm=Z['profiles'][k];cm=meta['commands'];idx=meta['columns']
    for x in ['old','new']:
        assert a[x]==sm[x],(k,x)
        checked+=len(a[x])*3
    assert bool(a['candidates'])==sm['alarm']
    for obj in a['minimal_examples']:
        witness(g,obj['change'],obj['trace']);nc+=1
    if arm in ['observed','rename']:
        def keyname(tag):
            c,p=map(int,tag.split('/'))
            return (cm[c],sum(1<<f for j,f in enumerate(idx) if p&(1<<j)))
        canon[i,arm]=[{keyname(t):v for t,v in a[q].items()} for q in ['old','new']]
    if arm=='observed':
        tag=lambda c,cols:str(cm.index(c))+'/'+str(sum(1<<idx.index(f) for f in cols))
        d,h,_=a['new'][tag(1,[0,1])]
        pulse=a['new'][tag(0,[2])][0]!=0
        lost=not a['new'][tag(0,[3])][2]
        assert (d is None or d>1+i//64 or not h or pulse)==E[i]
        assert lost==bool(i&32)
        if i in [0,1,2,8,32,65,69,81]:
            by[str(i)]={'key':k,'metadata':meta,'before':old,'after':g,'result':a}
    keys[i,arm]=k
    rows[arm][i]=dict(i=i,E_violation=E[i],EP_violation=plus[i],candidate_count=len(a['candidates']),
        minimal_count=len(a['minimal_examples']),automatic=bool(a['candidates']),directSMT=sm['alarm'],
        oneStep=a['local_delta'],traceInclusion=a['trace_delta'] is not None,neutralNative=native[k]['minK']==None)
assert len(E)==128 and len(answers)==len(truth)==512
for i in range(128):
    assert canon[i,'observed']==canon[i,'rename']
    assert rows['observed'][i]==rows['rename'][i]
dump(out/'examples.json',by)
metrics=[]
for arm,rr in rows.items():
    runs=[rr[i] for i in range(128)]
    tab(arm+'.csv',runs)
    for method in ['automatic','directSMT','oneStep','traceInclusion','neutralNative']:
        for target,Y in [('E',E),('E+progress',plus)]:
            metrics.append(dict(arm=arm,method=method,target=target,**confusion(Y,[r[method] for r in runs])))
tab('evaluation.csv',metrics)
summary={'16_original_models':dict(count=len(lab),description_classes=len(groups),mandatory_errors=ambiguity(groups),
      discrepancies=sum(r['original']!=r['neutral'] for r in lab),opposite_feasibility=sum((r['original']==None)!=(r['neutral']==None) for r in lab)),
      'B':dict(total_pairs=len(answers),SMT_field_matches=checked,examples_replayed=nc,
        observed_flags=sum(v['candidate_count'] for v in rows['observed'].values()),
        min_errors_raw_without_deadline=sum(E[i]!=E[i+64] for i in range(64)),
        old_E_vs_EP_different=sum(a!=b for a,b in zip(E,plus)),primary=[v for v in metrics if v['arm']=='observed'],
        ablations=[v for v in metrics if v['method']=='automatic' and v['arm'] in ('masked','noise')]),
}
dump(out/'summary.json',summary)
print('Public replay: matched profile and solver outputs')
