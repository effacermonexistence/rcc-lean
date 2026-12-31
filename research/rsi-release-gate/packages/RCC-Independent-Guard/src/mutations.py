"""Adversarial checks on disposable copies, never on originals."""
import tempfile,shutil,copy,json
from pathlib import Path
from netlist import check,sha,load,spec,synth_table
from readback import frame
ROOT=Path(__file__).resolve().parents[1]
def attacks(e):
    results={}
    def reject(k,f):
        try:f()
        except ValueError:results[k]='rejected'
        else:raise RuntimeError('accepted incorrect evidence '+k)
    orig=e/'m5-first';log=load(orig/'run.json')['events']
    with tempfile.TemporaryDirectory() as scratch:
        d=Path(scratch)
        for name in ['normal-sample','stop-sample','stop-ticket']:
            for phase in ('before','after'):
                src=orig/(name+'.'+phase+'.bin')
                shutil.copyfile(src,d/src.name)
            ticket=name.endswith('ticket')
            v=([118]*16 if name=='normal-sample' else [116]*16)
            def run(rows):frame(d,name,rows,4,v,65535,ticket,False)
            run(log[name])
            path=d/(name+'.after.bin');original=path.read_bytes()
            buf=bytearray(original);buf[4]^=1
            path.write_bytes(buf);rows=copy.deepcopy(log[name])
            next(r for r in rows if r[1]=='after')[2]=sha(buf)
            reject('alter-slot-and-rehash-'+name,lambda:run(rows))
            path.write_bytes(original)
        rows=copy.deepcopy(log['stop-sample'])
        def replay():frame(d,'stop-sample',rows,4,[116]*16,65535,False,False)
        replay()
        r=next(r for r in rows if r[1]=='trace');r[2]=r[2].replace('270','271',1)
        reject('mutate-warmup',replay)
        rows=copy.deepcopy(log['stop-sample']);rows[3],rows[5]=rows[5],rows[3]
        reject('swap-sample-and-before',replay)
        rows=copy.deepcopy(log['stop-sample']);next(r for r in rows if r[1]=='device')[2]='GPU 5 1 2'
        reject('fabricated-success',replay)
        other=e/'delay'
        for p in ('step.json','sequential.json'):shutil.copyfile(other/p,d/p)
        synth_table(d,5)
        reject('wrong-wait',lambda:synth_table(d,4))
        seq=load(d/'sequential.json')
        ff=next(c for c in seq['modules']['independent_guard']['cells'].values() if c['type']=='$_DFF_P_')
        ff['connections']['D']=ff['connections']['Q']
        (d/'sequential.json').write_text(json.dumps(seq))
        reject('self-loop-register',lambda:synth_table(d,5))
    check(len(results)==8)
    return results
if __name__=='__main__':print(json.dumps(attacks(ROOT/'evidence'),indent=2))
