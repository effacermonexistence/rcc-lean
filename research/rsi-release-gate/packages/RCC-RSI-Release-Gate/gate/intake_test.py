"""Review-lane *synthetic* trial. No external signers, no actual site credentials.
Even an internally consistent synthetic example only gets an inactive row.
"""
import time,os,tempfile,sys,copy,json
from pathlib import Path
import rcc as R
from acceptance import Ed25519PrivateKey,check,store

def exercise(build,dst):
    os.umask(0o077)
    lab=R.ROOT/'evidence/gate'
    p=R.load(lab/'lab-policy.json')
    keys={k:Ed25519PrivateKey.generate() for k in R.ROLES}
    p.update(lane='review',target='fixture/synthetic-review-only',
             keys={k:v.public_key().public_bytes_raw().hex() for k,v in keys.items()},
             cohort=R.digest(['case-01','case-02']))
    results={}
    with tempfile.TemporaryDirectory(prefix='rcc-trace-check-') as tmp:
        root=Path(tmp);st=root/'state';candidate=b'synthetic-review-data'
        R.init(st,build,p,b'synthetic-baseline')
        q=R.prepare(st,build,candidate)
        time.sleep(.050)
        t=R.now();u=t-5
        b=dict(request=q,lease=dict(start_ms=t,expiry_ms=t+540000,**p['limits']),
              domains=p['domains'],captured_ms=t,readout=[0]*5,
              map=dict(sources=1,fixed=1,migration=1,next_side=1,unknown=0,excluded=0),
              stock=dict(initial=0,inflow=0,drain=1),
              results=[dict(id='case-01',baseline=1,candidate=1),dict(id='case-02',baseline=0,candidate=1)])
        paths=('writer_refinement','coverage','independent_stop','residual_bound',
               'ledger_continuity','clock_calibration','fault_domains')
        fixtures={'attestation':dict(request_digest=R.digest(q),candidate=q['image'],site=q['site'],
                 stack=q['stack'],measured_ms=q['opened_ms'],quote_digest=R.sha(b'not-a-real-quote')),
              'control-case':dict(request_digest=R.digest(q),map_digest=R.digest(b['map']),
                 limits_digest=R.digest(p['limits']),stock_digest=R.digest(b['stock']),
                 sources={k:R.digest(['synthetic',k]) for k in paths}),
              'evaluation':b['results'],
              'instrumentation':dict(request_digest=R.digest(q),domains=b['domains'],
                 command_ms=u-8,sensed_ms=u-5,cut_ms=u,raw_digest=R.sha(b'not-a-real-record'),
                 frames=[dict(ms=u+j,present=7,activity=0,stock=0,arrivals=0,rearmed=False) for j in range(5)])}
        def package(data,body):
            for k in R.ARTS:store(root/(k+'.bin'),data[k])
            case=dict(body,artifacts={k:R.digest(v) for k,v in data.items()})
            return dict(body=case,signatures={k:v.sign(R.signed_bytes(k,case)).hex() for k,v in keys.items()})
        def attempt(name,expected,fn):
            prior=R.status(st,True)
            try:fn()
            except (R.Hold,FileNotFoundError) as e:
                reason=str(e) if isinstance(e,R.Hold) else type(e).__name__
                check(reason==expected and prior==R.status(st,True),(name,reason))
                results[name]=reason;return
            raise RuntimeError('unexpected admission '+name)
        bun=package(fixtures,b);(root/'attestation.bin').unlink()
        attempt('missing attestation file','FileNotFoundError',lambda:R.commit(st,build,candidate,bun,root))
        def trial(n,expected,**kw):
            fixtures2=copy.deepcopy(fixtures);t2=fixtures2['instrumentation']
            t2['frames'][1].update(kw.get('slot',{}))
            t2.update(kw.get('trace',{}));fixtures2['attestation'].update(kw.get('att',{}))
            fixtures2['control-case'].update(kw.get('plan',{}))
            update=dict(b,**kw.get('case',{}))
            if kw.get('short'):t2['frames'].pop()
            attempt(n,expected,lambda:R.commit(st,build,candidate,package(fixtures2,update),root))
        trial('different image quote','QUOTE_BINDING',att={'candidate':q['parent']})
        trial('different graph','PLAN_BINDING',plan={'map_digest':R.digest({})})
        trial('wrong challenge in instrument','TRIAL_BINDING',trace={'request_digest':R.digest('elsewhere')})
        trial('detection before request','EVENT_ORDER',trace={'sensed_ms':u-10})
        trial('propagation over limit','SLOW_TRIP',trace={'sensed_ms':u-12,'command_ms':u-14})
        trial('missing time slot','SAMPLE_COVERAGE',short=True)
        trial('timestamp duplicated','INCOMPLETE_FRAME',slot={'ms':u})
        trial('offline sensor','INCOMPLETE_FRAME',slot={'present':3})
        trial('different summary','TRACE_MISMATCH',slot={'activity':2})
        trial('reported pulse','OBSERVATION',slot={'activity':2},case={'readout':[0,2,0,0,0]})
        trial('masked by empty queue','TRIP_REFUTED',slot={'arrivals':1})
        trial('residual stock','TRIP_REFUTED',slot={'stock':1})
        trial('contact rearmed','TRIP_REFUTED',slot={'rearmed':True})
        check(len(results)==14)
        good=package(fixtures,b)
        action=R.commit(st,build,candidate,good,root)
        check(action['action']=='STAGE_ONLY' and R.status(st,True)['readback_sha256']==R.sha(candidate))
        record=dict(origin='SYNTHETIC_NORMALIZED_REPORTS',real_device=False,denials=results,
                    matching_case=action['action'],input_example=fixtures,example_body=good['body'])
        with dst.open('x') as f:json.dump(record,f,indent=2)
        print('Synthetic review: 14 rejected, 1 inactive only. No device attestation.',flush=True)
        return record

if __name__=='__main__':exercise(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
