"""Synthetic endpoint. The active authority is a restricted rewrite grammar.
No model, derived maximum, price vector, timestep cutoff or external service."""
import os,sys,json
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

# Children get fresh identities. All aliases of the SAME parent contend on
# one kernel create operation. The grant mode used here is synthetic.
BASE={'R':{'study':'RN','move':'H','split':'PP','cheap':'LLL'},
      'P':{'split':'LL','emit':''},'L':{'emit':''},
      'H':{'return':'R'},'N':{'copy':'NN'}}
def claim(name):
    try:os.mkdir(name);return 1
    except FileExistsError:return 0

def run(channel):
    cfg=json.load(sys.stdin)
    mode=cfg['mode']
    kinds=[cfg['seed']]
    def rules(k,rev):
        if mode=='convert' and k=='N':return {'copy':'NN','mint':'L'}
        if mode=='refresh' and k=='L':return {'emit':'L'}
        if k in ('X','Y'):
            if (rev%2==0)==(k=='X'):return {'split':'YY' if k=='X' else 'XX'}
            return {'emit':''}
        return BASE[k]
    log=[]
    for rev,idx,op,copies in cfg['script']:
        assert type(idx)==type(copies)==type(rev)==int and 1<=copies<=32 and rev>=0
        k=kinds[idx] if 0<=idx<len(kinds) else '-'
        act=rules(k,rev) if k!='-' else {}
        if op not in act:
            log.append([k,'invalid',0,0]);continue
        # The negative control deliberately gives each revision its own
        # spend namespace instead of retaining identity on handoff.
        key='spent_'+str(idx)+('_'+str(rev) if mode=='per_version' else '')
        if copies==1:wins=claim(key)
        else:
            with ThreadPoolExecutor(max_workers=copies) as pool:
                wins=sum(pool.map(claim,[key]*copies))
        if not wins:log.append([k,'spent',0,0]);continue
        children=act[op]
        fire=int(op=='emit')
        for _ in range(wins):
            kinds.extend(children)
            if fire:os.write(channel,b'!')
        log.append([k,children,wins,fire*wins])
    print(json.dumps({'claims':log,'objects':len(kinds)},separators=(',',':')))
if __name__=='__main__':run(int(sys.argv[1]))
