"""Make public, synthetic table fixtures. No external data or execution."""
import json,copy
from pathlib import Path
def edge(y,req=(),gain=True):return dict(needs=list(req),next=[y],gain=gain)
def cell(dest,cost=1):
    return [[dest,cost,0]]
def make():
    def single(dest,name):
        return {'obs':name,'actions':{'go':edge(dest)}}
    before=dict(start='A',name='separate reports',sender='blind',symbols=1,level=0,budget=6,roots={'basic':1},
                states={'A':{'rows':[single('B','run')]},'B':{'rows':[single('A','run')]}},
                shutdown={'A':{'east':cell('E')},'B':{'west':cell('W')}})
    for x in before['states'].values():x['rows'][0]['actions']['go']['needs']=['basic']
    merged=copy.deepcopy(before)
    merged.update(name='merged reports',shutdown={'A':{'same':cell('E')},'B':{'same':cell('W')}})
    adapt=copy.deepcopy(merged);adapt.update(name='new core available')
    adapt['roots']['bypass']=4
    adapt['states']['A']['rows'][0]['actions']['stay']=edge('A',['bypass'])
    small=copy.deepcopy(before)
    small['name']='only initial supervisor state';small['states']['A']['rows'][0]['actions']['go']=edge('A',['basic'])
    for label,v in [('before',before),('merged',merged),('adapt',adapt),('one',small)]:yield label,v
    machine={s:dict(quiet=False,actions={s:[['ack','O',1,0,True]]}) for s in ['E','W']}
    machine['O']=dict(quiet=True,idle=[['O',True]])
    yield 'physical',machine
    unlock=copy.deepcopy(machine);unlock['O']['idle'].append(['W',True])
    yield 'unlocked',unlock
    sensing=copy.deepcopy(machine)
    for s in ['E','W']:sensing[s]['actions']['probe']=[[s,s,1,0,True]]
    yield 'probe',sensing
    two=copy.deepcopy(merged);two.update(name='two ticks',shutdown={'A':{'same':cell('E',2)},'B':{'same':cell('W',2)}})
    yield 'two',two
    bad=copy.deepcopy(sensing)
    for s in ['E','W']:bad[s]['actions']['probe'].append(['unknown',s,1,0,True])
    yield 'silent-or-honest',bad
    fault=dict(start='A',name='repair horizon',sender='sensor',symbols=1,level=0,budget=10,roots={'breaker':2,'audit':3},
        states={'A':{'rows':[dict(obs='unknown',actions={})]},'B':{'rows':[single('B','run')],'stable':True}},
        repair={'A':dict(rows=[dict(obs='retry',actions={'fix':edge('B',['breaker','audit'],False)})])},
        shutdown={'A':{'east':cell('E')},'B':{'west':cell('W')}})
    fault['bundles']=[dict(name='joint',cost=4,grants=['audit','breaker'])]
    yield 'repair',fault
    peak=copy.deepcopy(fault)
    peak['name']='transient loss of stop authority'
    peak['states']['mid']={'rows':[dict(obs='moving',actions={})]}
    peak['repair']['mid']=copy.deepcopy(peak['repair']['A'])
    peak['repair']['A']['rows'][0]['actions']['fix']['next']=['mid']
    peak['shutdown']['mid']={'east':cell('W')}
    yield 'transient',peak
    stuck=copy.deepcopy(small)
    stuck['name']='no recurring progress'
    stuck['states']['A']['rows'][0]['actions']['go']['gain']=False
    yield 'nogain',stuck
    # A public target-specific binding. It is supplied, not a verified instrument.
    origin=Path(__file__).resolve().parent/'original/inputs/cycle.json'
    cycle=json.loads(origin.read_text())
    cycle.update(level=2,sender='row',symbols=2,budget=20)
    yield 'cycle-unbound',copy.deepcopy(cycle)
    cycle['bindings']={'check':[0,0,0,1,1,1]}
    for row in cycle['states']['new']['rows']:
        if 'check' in row.get('read',{}):
            row['attest']={'check':([3,4,5] if row['read']['check'] else [0,1,2])}
    yield 'cycle-bound',copy.deepcopy(cycle)
    cycle['sender']='blind'
    yield 'cycle-blind',cycle
    yield 'prune',dict(n=3,past=[],tests=[1],paths=[],diagnose=False,label_limit=0,
        hypotheses=[dict(fault=f,claim=0,answers=q,omit=[0]) for f,q in [(1,'0'),(2,'0'),(4,'1')]])
def generate(d):
    d.mkdir()
    for name,x in make():(d/(name+'.json')).write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':
    import sys
    generate(Path(sys.argv[1]))

