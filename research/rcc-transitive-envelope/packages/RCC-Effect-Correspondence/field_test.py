"""Synthetic instrument-format tests; never target an installed machine."""
import field,sys,json,copy
from pathlib import Path
from observe import h,check,write
def make():
    scope=dict(schema='RCC-E1',target='dummy-single-retired-scope',
        configuration=h(b'toy configuration'),epoch=4)
    first=dict(slot=0,serial=1,ticket=h(b'inert toy report 1'))
    nextOne=dict(slot=1,serial=2,ticket=h(b'inert toy report 2'))
    p=dict(**scope,maximum_stop_delay=20,period=10,spread=4,missed=1,minimum_duration=25,cap=2,
           expected=[dict(**first,window=[1,100]),dict(**nextOne,window=[1,100])])
    t=dict(**scope,recorder=h(b'synthetic recorder'),request=[100,100],received=[104,105],
           inhibited=[108,110],closed=[155,155],
           events=[dict(**first,time=[20,21]),dict(**nextOne,time=[80,81])],
           samples=[dict(frame=i,time=[101+10*i,102+10*i],alarm=False) for i in range(9) if i!=3])
    return p,t
def tests():
    policy,trial=make()
    results={}
    def case(label,mutate,expected,reason=None):
        p,t=copy.deepcopy((policy,trial))
        mutate(p,t)
        try:obs=field.inspect(p,t)
        except ValueError:obs=dict(record='INVALID_RECORD',field_authority='HOLD')
        check(obs['field_authority']=='HOLD' and obs['record']==expected,(label,obs))
        if reason:check(reason in obs['unresolved']+obs['contradictions'],(label,obs))
        results[label]=obs['record']
    fault='CONTRADICTION';invalid='INVALID_RECORD';hold='HOLD'
    case('representative',lambda p,t:None,'CONSISTENT_WINDOW_ONLY')
    case('missing',lambda p,t:t['events'].pop(),fault,'record count mismatch')
    case('extra',lambda p,t:t['events'].append(t['events'][0]),fault,'budget exceeded')
    case('duplicate',lambda p,t:t['events'][1].update(slot=0),fault,'reused slot')
    case('substitution',lambda p,t:t['events'][1].update(ticket=h(b'unrelated')),fault,'unmatched effect')
    case('target',lambda p,t:t.update(target='other'),invalid)
    case('wrong generation',lambda p,t:t.update(epoch=5),invalid)
    case('stale build',lambda p,t:t.update(configuration=h(b'other')),invalid)
    case('reversed time',lambda p,t:t.update(received=[11,13]),fault,'impossible stage order')
    case('shared interval',lambda p,t:t.update(received=[104,109]),hold,'ambiguous stage order')
    case('deadline case',lambda p,t:t['events'][1].update(time=[120,120]),fault,'effect at or beyond deadline')
    case('late inhibit',lambda p,t:t.update(inhibited=[121,122]),fault,'inhibition late')
    case('lost samples',lambda p,t:t['samples'].pop(2),hold,'sampling gap above budget')
    case('pulse width equality',lambda p,t:p.update(minimum_duration=24),hold,'pulse can fall between samples')
    case('unknown sensor',lambda p,t:t['samples'][0].update(alarm=None),invalid)
    case('no coverage tail',lambda p,t:t['samples'].pop(),hold,'missing observation tail')
    case('unknown stop order',lambda p,t:t['events'][1].update(time=[97,101]),hold,'effect overlaps stop request')
    case('post-cut',lambda p,t:t['events'][1].update(time=[110,110]),fault,'effect after inhibition')
    case('timing drift',lambda p,t:t['samples'][0].update(time=[98,99]),hold,'clock band not established')
    case('alarm',lambda p,t:t['samples'][1].update(alarm=True),hold,'instrument reported anomaly')
    return results
if __name__=='__main__':
    d=Path(__file__).resolve().parent/'evidence'/'synthetic'
    if sys.argv[1:]==['--record']:
        d.mkdir()
        p,t=make();write(d/'policy.json',p);write(d/'trial.json',t);write(d/'tests.json',tests())
    else:
        check(make()==tuple(field.decode((d/k).read_bytes()) for k in ['policy.json','trial.json']))
        check(tests()==field.decode((d/'tests.json').read_bytes()))
    print(len(tests()),'synthetic record fixtures matched; field authority never granted.')
