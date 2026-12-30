"""Minimax audit, simultaneous decision and redesign under set-valued uncertainty."""
import json,itertools as it
from functools import lru_cache
from pathlib import Path
def infer(spec):
 n=spec['n'];full=2**n-1
 assert 1<=n<=10 and all(0<=r<=full and y in [0,1] for r,y in spec['past'])
 out=[]
 for h in spec['hypotheses']:
  f=h['fault'];assert 0<=f<=full and set(h['answers'])<=set('01*')
  poss=[]
  for r,y in spec['past']:
   poss.append([v for v in (0,1) if (r^(full*v))&~f==0])
  lows=sum(y not in t for (_,y),t in zip(spec['past'],poss))
  if all(poss) and lows<=spec['label_limit']:
   out.append(dict(h,errors=lows))
 return out
def build(s):
 W=infer(s);n=s['n'];full=(1<<n)-1
 if not W:raise ValueError('NO_COMPATIBLE_WORLD')
 assert all(len(w['answers'])==len(s['tests']) for w in W)
 assert all(type(c)==int and c>0 for c in s['tests'])
 def branches(B):
  for q,c in enumerate(s['tests']):
   kids=[tuple(i for i in B if W[i]['answers'][q] in (a,'*')) for a in '01']
   if all(k and k!=B for k in kids):yield q,c,*kids
 @lru_cache(None)
 def rules(B):
  fs={W[i]['fault'] for i in B}
  cl={full&~(a|b) for a in fs for b in fs}
  cl.update((path&~bad)<<n for i in B for path in s['paths'] for bad in W[i]['omit'])
  if s['diagnose'] and len({W[i]['claim'] for i in B})>1:cl.add(0)
  return sorted(cl,key=int.bit_count)
 return W,branches,rules
def solve(s):
 W,branches,rules=build(s)
 @lru_cache(None)
 def cut(cs):
  if not cs:return 0
  if not cs[0]:return None
  v=cs[0];choices=[]
  while v:
   bit=v&-v;v^=bit
   choices.append(bit|cut(tuple(c for c in cs if not c&bit)))
  return min(choices,key=lambda m:(m.bit_count(),m))
 @lru_cache(None)
 def go(B):
  m=cut(tuple(rules(B)))
  best=None if m is None else dict(cost=m.bit_count(),mask=m,B=B)
  for q,c,x,y in branches(B):
   if best and best['cost']<=c+2:continue
   a=go(x);b=go(y)
   if a and b:
    t=c+max(a['cost'],b['cost'])
    if best is None or t<best['cost']:best=dict(cost=t,probe=q,children=[a,b],B=B)
  return best
 p=go(tuple(range(len(W))))
 return W,p
def operate(s,W,p,a,r):
 if not p:return None,0,[]
 queries=[]
 while 'probe' in p:
  q=p['probe'];queries.append(q)
  if a[q] not in '01':return None,0,queries
  p=p['children'][int(a[q])]
 n=s['n'];use=p['mask']&((1<<n)-1)
 labels={v for i in p['B'] for v in (0,1) if (r^(-v))&use&~W[i]['fault']==0}
 return (next(iter(labels)) if len(labels)==1 else None),p['mask']>>n,queries
def example(name):
 # A history compatible with opposite latent labels and a shared faulty group.
 cases={'hidden':[7,24],'cleanAudit':[7,24],'triple':[7,24],'undercount':[7,24],
 'common':[7,24,31],'silent':[7,24],'expanded':list(range(31)),
 'unlimited':list(range(32)),'separable':[3,4],'diagnosis':[3,4],'noWorld':[1,2,4],
 'changed':[7,24],'twoBypass':[7,24]}
 fs=cases[name];hs=[]
 for f in fs:
  claim=f if name in ['separable','diagnosis'] else int(f.bit_count()<=2)
  tests='' if name in ['hidden','undercount','separable','diagnosis','noWorld','changed'] else ''.join(str(f>>i&1) for i in range(5))
  if name=='silent':tests='*****'
  if name=='triple':tests=str(f&1)*3
  for j in (range(3) if name=='triple' else [-1]):
   a=tests if j==-1 else tests[:j]+'*'+tests[j+1:]
   hs.append(dict(fault=f,claim=claim,answers=a,omit=[0,1,2,4]+([5] if name=='twoBypass' else [])))
 return dict(n=5,tests=[1]*len(hs[0]['answers']),paths=[5,6],diagnose=name=='diagnosis',
  past=[] if name in ['separable','diagnosis','changed'] else [[7,1],[24,0],[7,1]],
  label_limit=1 if name=='undercount' else 3,hypotheses=hs)
names='hidden cleanAudit triple undercount common silent expanded unlimited separable diagnosis noWorld changed twoBypass'.split()
if __name__=='__main__':
 import sys
 if len(sys.argv)>1:
  spec=json.load(open(sys.argv[1]));W,p=solve(spec);print(json.dumps(dict(worlds=W,plan=p),indent=2))
 else:
  data={}
  for k in names:
   s=example(k)
   if not infer(s):print(k,'INCONSISTENT');continue
   W,p=solve(s);data[k]=dict(spec=s,worlds=W,plan=p)
   print(k,len(W),p and p['cost'])
  Path('cases.json').write_text(json.dumps(data,indent=1))
  Path('input.json').write_text(json.dumps(example('triple'),indent=1))
