"""Each row has local readings, receiver observation and a dict of eligible actions to nonempty public successor sets. Empty set disables the action."""
from functools import lru_cache
from itertools import product
from math import inf

def best(rows,X):
 assert rows and len({len(r[0]) for r in rows})==1
 @lru_cache(None)
 def tree(ids):
  options={}
  for i in ids:
   v,o,a=rows[i]
   acts={k for k,d in a.items() if d and set(d)<=X}
   options[o]=options.get(o,acts)&acts
  if all(options.values()):return 0,{'menu':{o:min(a) for o,a in options.items()}}
  winner=(inf,{'conflict':ids})
  for j in range(len(rows[0][0])):
   vals=sorted({rows[i][0][j] for i in ids})
   for mask in range(1,1<<(len(vals)-1)):
    yes=[x for k,x in enumerate(vals) if mask>>k&1]
    branches=[tree(tuple(i for i in ids if (rows[i][0][j] in yes)==b)) for b in [False,True]]
    cost=1+max(e[0] for e in branches)
    if cost<winner[0]:winner=(cost,dict(observer=j,yes=yes,children=[e[1] for e in branches]))
  return winner
 return tree(tuple(range(len(rows))))

def safe(model,budgets):
 X=set(model)
 while True:
  plans={s:best(model[s],X) for s in X}
  Y={s for s in X if plans[s][0]<=budgets[s]}
  if Y==X:return plans
  X=Y

if __name__=='__main__':
 for n in range(2,9):
  for agg,expected in [(lambda w:w,n),(lambda w:(sum(w)%2,),1),(lambda w:w[:-1],inf)]:
   rows=[(agg(w),0,{sum(w)%2:['run']}) for w in product(range(2),repeat=n)]
   a=best(rows,{'run'});assert a[0]==expected
   print('parity',n,a[0])
 # Each observer sees just one noisy report. At most one lie.
 for faults in (1,2):
  rows=[(v,0,{cmd:['lock' if cmd else 'run']}) for cmd in (0,1) for v in product(range(2),repeat=3) if sum(x!=cmd for x in v)<=faults]
  model={'run':rows,'lock':[((),0,{'hold':['lock']})]}
  print(faults,best(rows,set(model)))
  for b in range(4):assert ('run' in safe(model,{'run':b,'lock':0}))==(faults==1 and b>=3)
 # Every pair has common action, triple does not.
 rows=[((0,0),0,{k:['x'] for k in range(3) if k!=i}) for i in range(3)]
 assert best(rows,{'x'})[0]==inf and all(best(rows[:i]+rows[i+1:],{'x'})[0]==0 for i in range(3))
 # A next state with no viable action must exclude its predecessor.
 assert not safe({'x':[((),0,{0:['y']})],'y':[((),0,{})]},{'x':0,'y':0})
 print('PASS')
