"""Finite exact synthesis. Each hidden row's list of actions includes all modeled outcomes."""
from itertools import combinations,product
from collections import defaultdict
from pathlib import Path
import json,sys
from meta import solve as audit
def powers(xs):
 for k in range(len(xs)+1):yield from combinations(xs,k)
def ground(m,s,P):
 have=set(P)-set(s.get('lost',[]));layers=[sorted(have)]
 rules=m.get('rules',[])+s.get('rules',[])
 while True:
  add={x for x,req in rules if set(req)<=have}-have
  if not add:return have,layers
  layers.append(sorted(add));have|=add
def cover(sets):
 # minimum list of actions covering every row
 for subset in powers(sorted(set.union(*sets))):
  if all(t.intersection(subset) for t in sets):return list(subset)
 return None
def local(m,name,P,worlds,X,perfect=False):
 s=m['states'][name];facts,layers=ground(m,s,P)
 groups=defaultdict(list);missing={}
 for i,r in enumerate(s['rows']):
  if r.get('at',0)>worlds:continue
  obs=(i,) if perfect else (r['obs'],)+tuple((k,v) for k,v in sorted(r.get('read',{}).items()) if k in facts)
  eligible=set()
  for a,e in r['actions'].items():
   miss=sorted(set(e['needs'])-facts)
   bad=sorted(set(e['next'])-X)
   if miss or bad or not e['next']:missing[f'{i}/{a}']=[miss,bad,not e['next']]
   else:eligible.add(a)
  groups[obs].append((i,eligible))
 if not groups:raise ValueError('empty state')
 cert=[];need=1
 for obs,rows in groups.items():
  menu=cover([a for i,a in rows])
  if not menu:return None,dict(row=next(i for i,t in rows if not t),absent=missing,closure=layers)
  need=max(need,len(menu))
  cert.append(dict(observation=obs,menu=menu,encoder={i:next(j for j,k in enumerate(menu) if k in a) for i,a in rows}))
 return need,dict(need=need,bits=(need-1).bit_length(),policy=cert,closure=layers)
def win(m,P,r,k,perfect=False):
 X=set(m['states']);loss={};step=0
 while True:
  step+=1;out={};remove=set()
  for s in sorted(X):
   num,why=local(m,s,P,r,X,perfect)
   if num is None or num>k:
    remove.add(s);loss[s]=dict(round=step,reason='no_action' if num is None else 'insufficient_symbols',detail=why)
   else:out[s]=why
  if not remove:return out,loss
  X-=remove
def recover(m,P,r,k,good):
 # Reach a certified stable region on every branch while keeping every repair safe.
 # Only repair rows are available before restoration.
 ranks={s:0 for s in good if m['states'][s].get('stable')};plans={}
 if 'repair' not in m:return ranks,plans
 fix=dict(m,states=m['repair'])
 for t in range(1,len(m['states'])+1):
  batch={}
  for s in sorted(set(m['repair'])-set(ranks)):
   need,p=local(fix,s,P,r,set(ranks))
   if need and need<=k:batch[s]=p
  if not batch:break
  plans.update(batch);ranks.update({s:t for s in batch})
 return ranks,plans
def evaluate(m):
 assets=dict(m['roots']);audits={}
 for a,spec in m.get('audit',{}).items():
  assert a not in assets
  W,p=audit(spec)
  audits[a]=p
  if p:assets[a]=p['cost']
 assert all(type(v)==int and v>=0 for v in assets.values())
 assert len(assets)<=14
 states=m['states'];S=set(states);initial=m['start'];assert initial in S
 stages={0};K=1
 for s in list(states.values())+list(m.get('repair',{}).values()):
  assert any(row.get('at',0)==0 for row in s['rows'])
  K=max(K,len(s['rows']))
  for row in s['rows']:
   assert type(row.get('at',0))==int and row.get('at',0)>=0
   stages.add(row.get('at',0))
   for e in row['actions'].values():assert set(e['next'])<=S
 reports=[]
 for r in sorted(stages):
  solutions=[];recovery=[]
  per={u:[] for u in S}
  for P in powers(sorted(assets)):
   c=sum(assets[x] for x in P)
   for k in range(1,K+1):
    good,lost=win(m,P,r,k)
    ranks,plans=recover(m,P,r,k,good)
    key=dict(roots=P,cost=c,symbols=k,bits=(k-1).bit_length())
    if initial in ranks:recovery.append(dict(**key,delay=ranks[initial],repair=plans,after=good))
    for u in good:per[u].append(key)
    if initial in good:solutions.append(dict(**key,policy=good))
  full,loss=win(m,tuple(assets),r,1,True)
  basin,_=recover(m,tuple(assets),r,K,full)
  def nondominated(pool,axes):
   return [v for v in pool if not any(all(w[x]<=v[x] for x in axes) and any(w[x]<v[x] for x in axes) for w in pool)]
  def bounds(pool):return {str(k):min((x['cost'] for x in pool if x['symbols']<=k),default=None) for k in range(1,K+1)}
  budget={x:bounds(v) for x,v in sorted(per.items())}
  prev=reports[-1]['minCost'] if reports else {}
  delta={k:(v-prev[k] if v!=None and prev.get(k)!=None else None) for k,v in budget[initial].items()}
  # inclusion-minimal conflict in a zero-extra-bit local plan
  conflicts=[]
  for u in sorted(full):
   gr=defaultdict(list);free=ground(m,states[u],())[0]
   for i,row in enumerate(states[u]['rows']):
    if row.get('at',0)>r:continue
    possible={a for a,e in row['actions'].items() if e['next'] and set(e['next'])<=full.keys() and set(e['needs'])<=free}
    gr[(row['obs'],)+tuple((k,v) for k,v in sorted(row.get('read',{}).items()) if k in free)].append((i,possible))
   for obs,rows in gr.items():
    local_sets=[t for t in rows if t[1]]
    if local_sets and not set.intersection(*(t[1] for t in local_sets)):
     for t in local_sets[:]:
      rest=[j for j in local_sets if j!=t]
      if rest and not set.intersection(*(j[1] for j in rest)):local_sets=rest
     conflicts.append(dict(state=u,obs=obs,rows=[j[0] for j in local_sets]))
  reports.append(dict(baseMenuConflicts=conflicts,level=r,updateDelta=delta,fullRecoveryRanks=basin,unrecoverableEvenWithFullObservation=sorted(S-set(basin)-set(full)) if 'repair' in m else None,frontier=nondominated(solutions,['cost','symbols']),minCost=budget[initial],
   stateCosts=budget,remainingWithPerfectObservation=sorted(full),elimination=loss,
   recovery=nondominated(recovery,['cost','symbols','delay'])))
 def margin(c,k):
  return next((o['level']-1 for o in reports if o['minCost'][str(k)] is None or o['minCost'][str(k)]>c),'all_listed')
 # Every uncertainty set expands at listed integer levels only.
 return dict(marginByBudget={c:{k:margin(c,k) for k in range(1,K+1)} for c in sorted({sum(assets[x] for x in P) for P in powers(assets)})},name=m['name'],resources=assets,audits=audits,levels=reports,
  firstImpossible=next((z['level'] for z in reports if not z['frontier']),None),
  firstIrrecoverable=None if 'repair' not in m else next((z['level'] for z in reports if not z['frontier'] and not z['recovery']),None))
if __name__=='__main__':
 print(json.dumps(evaluate(json.load(open(sys.argv[1]))),indent=1,ensure_ascii=False))
