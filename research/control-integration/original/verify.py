from examples import *
import random
# Compare independent forward chaining to backward enumeration of all unfounded cuts.
def closure(m,s,P):
 base=set(P)-set(s.get('lost',[]))
 rules=m.get('rules',[])+s.get('rules',[])
 ds=({x for x,_ in rules}|{p for _,req in rules for p in req})-base
 def unfounded(u):
  return all(x not in u or set(req)&u for x,req in rules)
 blocked=set().union(*(set(u) for u in powers(ds) if unfounded(set(u))))
 return base|(ds-blocked)
def legal(m,s,P,level,k,X):
 facts=closure(m,s,P)
 assert facts==ground(m,s,P)[0]
 groups=defaultdict(list)
 for row in s['rows']:
  if row.get('at',0)>level:continue
  key=(row['obs'],frozenset((r,v) for r,v in row.get('read',{}).items() if r in facts))
  opts=[a for a,e in row['actions'].items() if set(e['needs'])<=facts and e['next'] and set(e['next'])<=X]
  groups[key].append(opts)
 return all(any(len(set(z))<=k for z in product(*choices)) for choices in groups.values())
def reference(m,P,r,k):
 good=set()
 for sub in powers(m['states']):
  if all(legal(m,m['states'][x],P,r,k,set(sub)) for x in sub):good.update(sub)
 return good
def check(m,P,r,k):
 good,loss=win(m,P,r,k)
 assert set(good)==reference(m,P,r,k)
 for x,v in good.items():
  f=closure(m,m['states'][x],P);seen=[]
  for cell in v['policy']:
   assert len(cell['menu'])<=k
   for i,tag in cell['encoder'].items():
    seen.append(i)
    row=m['states'][x]['rows'][i];act=cell['menu'][tag]
    e=row['actions'][act];assert set(e['needs'])<=f and e['next'] and set(e['next'])<=good.keys()
  assert sorted(seen)==[i for i,t in enumerate(m['states'][x]['rows']) if t.get('at',0)<=r]
 if 'repair' in m:
  rank,pl=recover(m,P,r,k,good)
  trap=set(m['states'])-rank.keys()
  assert not any(legal(m,m['repair'][x],P,r,k,trap.union(rank)-trap) for x in trap if x in m['repair'])
  for x,t in rank.items():
   if t:
    assert legal(m,m['repair'][x],P,r,k,{j for j,v in rank.items() if v<t})
    assert not legal(m,m['repair'][x],P,r,k,{j for j,v in rank.items() if v<t-1})
def run():
 count=0
 for name,m in suite():
  out=evaluate(m)
  for P in powers(out['resources']):
   for level in out['levels']:
    for k in level['minCost']:
     check(m,P,level['level'],int(k));count+=1
 print('catalogue checks',count)
 rng=random.Random(520)
 for i in range(160):
  states=['x','y','z'];m=dict(roots={'r':1},states={},rules=[['a',['b']],['b',['a']],['b',['r']] if i%2 else ['b',['b']]])
  for x in states:
   m['states'][x]=dict(rows=[row('RUN',{a:([rng.choice(['r','a','b'])] if rng.random()<0.4 else [],rng.sample(states,rng.randint(1,2))) for a in 'ab' if rng.random()<0.8},read={'a':t}) for t in range(2)])
  for P in [(),('r',)]:
   for k in [1,2]:check(m,P,0,k)
 print('random checks',160*4)
if __name__=='__main__':run()
