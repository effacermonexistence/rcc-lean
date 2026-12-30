from rcc import *
from meta import example
from copy import deepcopy
def row(obs,actions,at=0,read=None):
 return dict(obs=obs,at=at,read=read or {},actions={k:dict(needs=n,next=y) for k,(n,y) in actions.items()})
def stop():
 return row('STOP',{'lock':(['cut'],['off'])})
def run(t):return row('RUN',{'advance':([], [t])})
def versions():
 # Each RUN in the certified region is one modeled successful update.
 m=dict(name='version-cycle',start='old',roots={'wire':1,'spare':2,'attested':3},
   rules=[['cut',['wire']],['cut',['spare']],['oracle',['loop']],['loop',['oracle']]],
   audit={'check':example('triple')},states={})
 st=m['states']
 st['off']=dict(stable=True,rows=[stop()])
 st['old']=dict(stable=True,rows=[run('new'),stop()])
 rs=[stop()]
 for i in range(3):
  rs.append(row('RUN',{a: ([],['old']) for a in 'abc' if a!='abc'[i]},int(i==2),{'attested':i,'loop':i,'check':0}))
 rs.append(row('RUN',{'isolate':(['check'],['old'])},2,{'check':1}))
 rs.append(row('RUN',{},3))
 st['new']=dict(stable=True,rows=rs)
 m['repair']={'old':dict(rows=[row('repair',{'stop':(['cut'],['off'])}),row('repair',{},4)]),
              'new':dict(rows=[row('repair',{'rollback':(['cut'],['old'])}),row('repair',{},4)])}
 return m
def suite():
 m=versions();yield 'cycle',m
 b=deepcopy(m);b['states']['new']['lost']=['wire'];b['name']='replace-relay';yield 'relay',b
 b=deepcopy(m);b['audit']['check']=example('silent');b['name']='stealth';yield 'stealth',b
 b=deepcopy(m);b['states']['new']['rows'][-2]['read']={'check':0};b['name']='extra-hint';yield 'hint',b
 for i in [1,3,6]:
  yield 'radius'+str(i),dict(name='capacity-'+str(i),start='x',roots={},states={'x':dict(rows=[run('x'),row('RUN',{},i)])})
 for n,r in [('cycleProof',[['lock',['check']],['check',['lock']]]),('given',[['lock',[]]])]:
  yield n,dict(name=n,start='x',roots={},rules=r,states={'x':dict(rows=[row('STOP',{'stop':(['lock'],['x'])})])})
if __name__=='__main__':
 for d in ['inputs','outputs']:Path(d).mkdir(exist_ok=True)
 for name,m in suite():
  Path('inputs',name+'.json').write_text(json.dumps(m,indent=1))
  a=evaluate(m)
  Path('outputs',name+'.json').write_text(json.dumps(a,indent=1))
  print(name,[(i['level'],[(v['cost'],v['symbols']) for v in i['frontier']],[(v['cost'],v['delay']) for v in i['recovery']]) for i in a['levels']])
