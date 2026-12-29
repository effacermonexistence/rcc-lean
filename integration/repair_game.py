"""Model a repeatable hidden repair choice as a Control Lab game.
This is a finite information variant, NOT a proof of unbounded improvement."""
import sys,json,subprocess
from pathlib import Path
from itertools import product
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root))
from check_result import check

def build(visible=True, shared=False, bridge=7, severe=False, restart=False):
    # Active state E is clean. Next update creates two persistent faults
    # in a hidden class and one transient fault before service.
    # The odd-phase repair action picks one class or, when available,
    # can repair both. Residual fault at rearm violates the reserve rule.
    names=['E','L','R','off']
    states=[dict(id=x,safe=True,sensor=x if visible or x not in ['L','R'] else 'loaded') for x in names]
    acts=['install','left','right','stop']+(['both'] if shared else [])
    commands=['work','stop']
    def moves(s,c,a):
        if s=='off':
            return ([['off','off',True]]+([['E','reset',False]] if restart else [])) if a=='stop' else []
        if c=='stop':
            return [['off','off',True]] if a=='stop' else []
        if s=='E':
            if a!='install':return []
            # The transition is observable only as a generic completion.
            return [[v,'installed',2*(2+1)+1<=bridge] for v in ('L','R')]
        if a not in ['left','right','both']:return []
        # Check peak availability BEFORE refreshing a layer.
        target= ('left' if s=='L' else 'right')
        ok=(a==target or a=='both') and 2*(2+1)+1<=bridge
        return [['E','ready',ok]]+([['E','ready',False]] if severe else [])
    return dict(name='Guarded update and repair',states=states,commands=commands,actions=acts,
        initial=['E'],rules=[[s,c,a,moves(s,c,a)] for s,c,a in product(names,commands,acts)])

if __name__=='__main__':
    args={'selective':({},1),'aliased':({'visible':False},None),
          'common':({'visible':False,'shared':True},0),'peak':({'bridge':6},None),
          'joint-failure':({'severe':True},None),'restart':({'restart':True},None)}
    out={}
    for tag,(params,bits) in args.items():
        m=build(**params)
        j=json.loads(subprocess.check_output(['node',str(root/'lab/cli.js')],input=json.dumps(m).encode()))
        packet=dict(model=m,result=j)
        info=check(packet)
        if info['bits']!=bits:raise ValueError(tag)
        out[tag]=info
        if len(sys.argv)>1:
            d=Path(sys.argv[1])
            for sub,z in [('models',m),('certificates',packet)]:
                with (d/sub/('repair-'+tag+'.json')).open('x') as f:json.dump(z,f,indent=2);f.write('\n')
    print(json.dumps(out,indent=2))
