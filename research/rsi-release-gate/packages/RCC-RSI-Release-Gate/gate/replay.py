"""Offline, non-authorizing reproduction of a recorded lab decision.
Checks historical bytes at historical decision time, never mutates a registry.
The local toolchain fingerprint can differ across independently built hosts.
"""
import sys
from pathlib import Path
import rcc as R
from acceptance import gpu,check
def verify(build,src):
    s=R.load(src/'before.json');case=R.load(src/'lab-case.json')
    if src.resolve()==(R.ROOT/'evidence/gate').resolve():
        h=R.load(src/'historical-build.json')
        check(R.digest(h)==s['engine'] and h['version']=='4.19.0')
        check(h['adapter']==R.file_digest(R.ROOT/'gate/rcc.py'))
        check(h['entry']==R.file_digest(R.ROOT/'gate/Decide.lean'))
        check(h['sources']=={x.name:R.file_digest(x) for x in (R.ROOT/'proof').glob('*.lean')})
        check(set(h['modules'])=={n[:-5]+'.olean' for n in h['sources']})

    p=R.validate_policy(R.load(src/'lab-policy.json'))
    report=R.load(src/'results.json')
    rec=report['release'];q=s['pending'];b=case['body']
    check(s['policy']==p and p['lane']==rec['lane']=='lab' and report['physical_certification'] is False)
    evidence=R.ROOT/'evidence'
    old=gpu.measured(evidence/'gpu','stale')
    new=gpu.measured(evidence/'gpu','point')
    ref=(evidence/'contact/device.rom').read_bytes()
    ids=[f'contact:{j}' for j in range(4096)]
    check(len(old)==len(new)==len(ref)==4096 and ref==new and new!=old)
    check(R.digest(ids)==p['cohort'])
    check(q==dict(schema=R.SCOPE,lane='lab',target=p['target'],parent=R.sha(old),image=R.sha(new),
        generation=1,site=p['site'],stack=p['stack'],policy=R.digest(p),checker=s['engine'],
        challenge=R.hexstr(q['challenge']),opened_ms=s['time']))
    check(s['head']==R.sha(old)==rec['prior'] and s['generation']==0 and not s['halted'])
    check(s['side']==p['initial_side'] and rec['checker']==s['engine'])
    check(rec['case']==R.digest(b) and rec['sequence']==1 and rec['target']==p['target'])
    bits,scores=R.validate(s,case,src)
    check(bits==15 and scores==[2*int(i==k)+int(j==k) for i,j,k in zip(old,new,ref)])
    check(rec['wins']==scores.count(1)==3024 and rec['regressions']==scores.count(2)==0 and rec['rows']==len(scores))
    check((src/'control-case.bin').read_bytes()==(R.ROOT/'logs/SUMMARY.json').read_bytes())
    check((src/'instrumentation.bin').read_bytes()==(evidence/'gpu/gpu.json').read_bytes())
    check(rec['expiry_ms']==b['lease']['expiry_ms'])
    check(0<=rec['final_check_ms']-rec['decision_ms']<=p['max_check_ms'])
    check(rec['final_check_ms']+sum(p['limits'].values())<rec['expiry_ms'])
    data=R.wire(s,R.sha(new),b,bits,scores,rec['decision_ms'])
    check(data==(src/'wire.txt').read_bytes() and R.sha(data)==rec['wire'])
    check(R.decide(build,data)==rec['wire'])
    check(rec['action']=='STAGE_ONLY' and report['after']['effect']=='INACTIVE_REGISTRY_ONLY')
    check(report['after']['readback_sha256']==rec['candidate']==report['after']['head']==R.sha(new))
    checks=report['decisions']
    check(len(checks)==len({c['case'] for c in checks})==32)
    print('Historical LAB signatures, 4 attachments, observation pairs, exact decision wire and Lean result match.',flush=True)
    return report

def rerun(build,out):
    import acceptance
    saved=verify(build,R.ROOT/'evidence/gate')
    acceptance.run(build,out)
    fresh=verify(build,out)
    check(all(saved[k]==fresh[k] for k in ('decisions','cli','consumer','origin')),'unexpected test delta')
    for k in ('action','sequence','target','prior','candidate','rows','wins','regressions','lane','engine'):
        check(saved['release'][k]==fresh['release'][k],k)
    print('New challenge, new lab keys, same downstream outcomes. No field authorization.',flush=True)

if __name__=='__main__':verify(Path(sys.argv[1]).resolve(),R.ROOT/'evidence/gate')
