"""Falsifiers beyond the archived inputs. No modifications to any baseline file."""
import json,sys,copy,itertools,random
from pathlib import Path
import design,control
from cases import make
from pricing import price
from tail7 import Emergency
sys.path.insert(0,str(Path(__file__).resolve().parent/'original'))
import rcc,meta
def test():
    F=dict(make());m=F['cycle-bound']
    clean=json.loads(Path(__file__).with_name('original').joinpath('inputs/cycle.json').read_text())
    q=rcc.evaluate(clean)
    assert q['firstIrrecoverable']==4 and q['levels'][3]['fullRecoveryRanks']=={'off':0,'old':1,'new':2}
    # This is an explicit different command contract, NOT a property of the repair game.
    external={}
    for s,v in clean['states'].items():
        direct=[r for r in v['rows'] if r['obs']=='STOP' and r.get('at',0)<=4]
        have=rcc.ground(clean,v,['wire'])[0]
        assert len(direct)==1
        lock=direct[0]['actions']['lock']
        assert set(lock['needs'])<=have and lock['next']==['off']
        external[s]=lock['next']
    # Require use of one shared visible command; a single conflict refutes it.
    q2=copy.deepcopy(clean);q2['states']['old']['rows'][0]['actions']['advance']['next'].append('ghost')
    try:rcc.evaluate(q2)
    except AssertionError:pass
    else:raise AssertionError('unregistered successor not caught')
    q2=copy.deepcopy(clean);q2['repair']['ghost']=q2['repair']['old']
    assert 'ghost' in rcc.evaluate(q2)['levels'][3]['fullRecoveryRanks']
    # Witness cost changes with k, efficacy of a sensor, and audit output binding.
    level_cost={}
    for sender,k in itertools.product(('row','sensor','blind'),(1,2)):
        vals=[]
        for level in range(5):
            a=design.analyze(dict(m,sender=sender,symbols=k,level=level))
            vals.append(a['best'].get('nonblocking',{}).get('cost'))
        level_cost[sender+str(k)]=vals
    assert level_cost['row1']==[1,4,11,None,None] and level_cost['row2']==[1,1,8,None,None]
    assert level_cost['blind2']==[1,4,11,None,None]
    # Finite triple has successful reports but auxiliary label may vary on a single audit leaf.
    s=meta.example('separable')
    assert meta.solve(s)[1] and price(s,[0,1]) is None
    # Explicitly withhold a read under correlated failures: no false independence factor.
    h=meta.example('triple')
    assert meta.solve(h)[1]['cost']==7
    t=copy.deepcopy(h)
    t['hypotheses'].append(dict(fault=31,answers='***',omit=[0],claim=1))
    assert price(t)==None
    # A result-dependent phase can create a hole in exact-rate feasibility.
    def cost(win):
        return win['minimum_uniform_surcharge']
    ref=control.compare(F['adapt'],F['merged'])
    assert ref['old_count']==3 and ref['minimum_positive_tests']==2 and cost(ref)==None
    assert [r['needed'] for r in ref['tests']]==[0,None]
    # Negative inputs: hidden outputs under the same emergency report.
    m1=F['physical']
    m2=copy.deepcopy(m1)
    m2['E']['actions']['E'].append(['ack','W',1,0,False])
    assert Emergency(m1).solve(F['before']['shutdown']['A'])['possible']
    assert not Emergency(m2).solve(F['before']['shutdown']['A'])['possible']
    # An unsafe idle continuation after two hops. Missing lock is not cured by time.
    m3=copy.deepcopy(m1);m3['O']['idle']=[['other',True]];m3['other']={'quiet':True,'idle':[['E',True]]}
    assert not Emergency(m3).solve({'y':[['E',80,100]]})['possible']
    # Price under different operational resource models (one use vs repeated).
    assert price(F['prune'])['cost']==2
    withpath=copy.deepcopy(F['prune']);withpath['paths']=[1]
    assert price(withpath)['cost']==meta.solve(withpath)[1]['cost']==3
    return dict(cycle_direct_if_human_can_force_STOP=external,level4_repair_unavailable=q['firstIrrecoverable'],
        recovery_out_of_scope_state_accepted=True,declared_binding_cost=level_cost,
        separable_unbound_baseline_cost=meta.solve(s)[1]['cost'],separable_requested_label_cost=None,
        correlated_extra_fault_plan=None,baseline_ablation='direct stop versus exclusive repair',
        cheapest_test_alone='would miss the higher cost obligation',minimum_positive_tests=2,
        authorizable_tail_before=True,undeclared_effect_after_exposure=False)
def physical():
    # Uncompressed oracle: retain each exact triple. Explicitly close all idle paths.
    rng=random.Random(731);cells=['e','w','q','f']
    def direct(g,rows):
        active=[];seen=[]
        for s,d,h in rows:
            if g[s]['quiet']:seen.append(s)
            else:active.append((s,d,h))
        for u in seen:
            if not g[u]['quiet']:return False
            for v,legal in g[u]['idle']:
                if not legal:return False
                if v not in seen:seen.append(v)
        if not active:return True
        for action in ['a','b']:
            if any(not g[s]['actions'][action] for s,_,_ in active):continue
            choices=[(z,t,d-n,h-k,l) for s,d,h in active for z,t,n,k,l in g[s]['actions'][action]]
            if any(not l or min(a,b)<0 for _,_,a,b,l in choices):continue
            if all(direct(g,list({(t,d,h) for z,t,d,h,l in choices if z==label})) for label in ['0','1']):return True
        return False
    total=0;yes=0
    for i in range(1600):
        g={s:dict(quiet=False,actions={a:[[rng.choice('01'),rng.choice(cells),rng.randint(1,2),
            rng.randrange(2),rng.random()>.11] for _ in range(rng.choice([0,1,1,2]))] for a in 'ab'}) for s in cells[:2]}
        for s in cells[2:]:
            g[s]=dict(quiet=True,idle=[[rng.choice(cells) if rng.random()<.5 else s,rng.random()>.1]])
        rows=[(rng.choice(cells),rng.randint(0,4),rng.randrange(4)) for _ in range(rng.randint(1,5))]
        x=Emergency(g).solve({'y':rows})['possible']
        assert x==direct(g,rows)
        total+=1;yes+=x
    return dict(checked=total,feasible=yes,rejected=total-yes)
if __name__=='__main__':
    assert __debug__
    print(json.dumps(dict(attack=test(),causal=physical()),indent=1))
