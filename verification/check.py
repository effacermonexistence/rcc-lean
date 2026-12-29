"""Joint release audit. Independent imports; the environment is inspected AFTER compilation."""
from pathlib import Path
import json, re, hashlib, subprocess

BASE=Path(__file__).resolve().parent
ROOT=BASE.parent
ORDER='Cells Reduction Antichains Binary Families Trials Certification QueryCost Service Deadline Slots Band'.split()
PROOFS=ROOT/'independent-proofs'

def guard(ok,reason):
    if not ok: raise SystemExit('Release audit: '+reason)

def data(name):
    return json.loads((BASE/name).read_text(encoding='utf-8'))

def digest(f): return hashlib.sha256(f.read_bytes()).hexdigest()

def verify(build,lean,env,old,allow):
    def call(*args):
        return subprocess.run([lean,'-DwarningAsError=true',*args],cwd=build,env=env,
            text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    def run(*args):
        res=call(*args)
        if res.returncode:raise SystemExit(res.stdout)
        return res.stdout
    index=data('theorems.json')
    guard(len(index)==443 and len(old['axioms'])==369,'unexpected base')
    guard(set(ORDER)=={p.stem for p in (PROOFS).glob('*.lean')},'modules')
    inventory=data('evidence/v130-inventory.json')
    for rel,item in inventory.items():
        if rel.endswith('.lean'): guard(digest(ROOT/rel)==item['sha256'],rel)
    classed=json.loads((ROOT/'prior-art/classification.json').read_text())
    guard(set(index)==set(classed),'classification')
    prior=sorted({row['module'] for row in old['kernel'].values()})
    guard(len(prior)==50,'legacy import set')
    new=[]
    sources=set()
    for m in ORDER:
        p=PROOFS/(m+'.lean')
        code=p.read_text()
        clean=re.sub(r'/-.*?-/|--[^\n]*','',code,flags=re.S)
        guard(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern|partial|opaque|elab|macro|set_option)\b|#(?!print axioms)',clean),'forbidden in '+m)
        guard(set(re.findall(r'^import (\S+)$',clean,re.M))<=set(prior),m+' imports')
        ns,=re.findall(r'^namespace (\S+)$',code,re.M)
        named=[ns+'.'+s for s in re.findall(r'^theorem (\w+)',code,re.M)]
        for name in named:
            f,line=index[name]
            guard(f=='independent-proofs/'+p.name and code.splitlines()[line-1].startswith('theorem '+name.split('.')[-1]+' '),name+' source')
        sources.update(ns+'.'+s for s in re.findall(r'^(?:noncomputable )?(?:def|abbrev|structure|inductive|theorem) (\w+)',code,re.M))
        guard(named==re.findall(r'^#print axioms (\S+)$',code,re.M),m+' axiom coverage')
        (build/p.name).write_bytes(p.read_bytes())
        run('-o',m+'.olean',p.name)
        guard(digest(build/p.name)==digest(p) and (build/(m+'.olean')).is_file(),m+' build')
        print('Checked',m,digest(p),len(named),'public declarations')
        prior.append(m)
        new+=named
    guard(len(new)==74 and len(set(new)|set(old['axioms']))==443 and
          set(index)==set(new)|set(old['axioms']),'declarations')
    top=''.join('import '+m+'\n' for m in prior)
    def script(n,content):
        (build/n).write_text(content)
        return run(n)
    types=script('FinalTypes.lean',top+'set_option format.width 4000\nset_option pp.deepTerms true\nset_option pp.proofs true\n'+''.join('#check @'+n+'\n' for n in index))
    recorded={item.strip().split()[0].lstrip('@').split('.{')[0]:item.strip()
              for item in re.split(r'(?=^@?RCC\w*\.\S+ :)',types,flags=re.M) if item.strip()}
    guard(set(recorded)==set(index) and all(recorded[n]==classed[n]['type_lean'] for n in index),'type drift')
    guard(data('evidence/imports.json')=={Path(f).stem: sorted(set(re.findall(r'^import (\w+)',(ROOT/f).read_text(),re.M))) for f,_ in index.values()},'imports')
    out=script('FinalJoint.lean',top+''.join('#print axioms '+n+'\n' for n in index))
    print(out,end='')
    def csv(s):return sorted({x.strip() for x in s.split(',') if x.strip()})
    axes={}
    for name in index:
        hits=list(re.finditer("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",out))
        guard(len(hits)==1,name+' print')
        axes[name]=csv(hits[0][1] or '')
        guard(set(axes[name])<=allow and axes[name]==old['axioms'].get(name,axes[name]),name+' dependency')
    guard(axes==data('evidence/axioms.json'),'recorded dependency drift')
    header='import Lean\n'+top+'def proofModules : List String := '+json.dumps(prior)+'\n'
    scan=script('FinalRead.lean',header+(ROOT/'boundary/inspect.txt').read_text())
    graph={}
    for l in scan.splitlines():
        if not l.startswith('RCCDEP|'):continue
        _,m,n,k,deps,axioms=l.split('|')
        guard(m in prior and n not in graph,'module mismatch: '+n)
        graph[n]=dict(module=m,kind=k,uses=csv(deps),axioms=csv(axioms))
    for name in index:
        item=graph[name]
        guard(item['kind']=='theorem' and item['module']==Path(index[name][0]).stem and
              item['axioms']==axes[name],name+' environment mismatch')
    roots=sources|{n for n,x in old['kernel'].items() if x['in_source_or_proof_closure']}
    todo=list(roots|{n for n,x in graph.items() if x['kind']=='theorem'})
    used=set()
    while todo:
        n=todo.pop()
        if n in used: continue
        guard(n in graph and graph[n]['kind'] not in ('axiom','opaque') and
              set(graph[n]['axioms'])<=allow,n+' invalid source/proof dependency')
        used.add(n)
        todo.extend(graph[n]['uses'])
    for n,row in graph.items():
        row['in_source_or_proof_closure']=n in used
        if row['kind']=='axiom' or not set(row['axioms'])<=allow:
            guard(n not in used and row['kind'] in ('definition','axiom') and
                  re.search(r'\._(cstage\d+|elambda_\d+|spec_\d+)(\.|$)',n),'compiler entry: '+n)
    # Dependencies within an inductive block may cycle. Check theorem reachability
    # through auxiliaries as well as through the public theorem interface.
    def deps(n):
        ds=set()
        todo=graph[n]['uses'][:]
        while todo:
            node=todo.pop()
            if node in ds:continue
            ds.add(node)
            todo.extend(graph[node]['uses'])
        return ds
    origin={n:row['module'] for n,row in graph.items()}
    for n in index:
        follow=deps(n)
        guard(n not in follow,n+' back edge')
        guard(classed[n]['path']==index[n][0] and classed[n]['line']==index[n][1] and
              classed[n]['sha256']==digest(ROOT/index[n][0]),n+' source identity')
        if n in new:
            older={v for v in follow if origin[v] not in ORDER and graph[v]['kind']=='theorem' and v!='RCC.REVAS.deliver.eq_1'}
            guard(all(v=='RCC.Battery.injectionSize' or v.startswith('RCC.Battery.injectionSize.') for v in older),
                  n+' old proof dependence '+str(sorted(older)[:25]))
            if origin[n] in ['Reduction','Cells']:guard(not older,n+' not independent')
    stable={n:row for n,row in graph.items() if n in used}
    guard(all(classed[n]['axioms']==axes[n] and classed[n]['uses']==stable[n]['uses'] for n in index),'dependency map')
    guard(stable==data('evidence/graph.json'),'source/proof graph drift')
    guard(axes==data('evidence/axioms.json'),'recorded dependency drift')
    guard(all(classed[n]['axioms']==axes[n] and classed[n]['uses']==stable[n]['uses'] for n in index),'dependency map')
    guard(stable==data('evidence/graph.json'),'source/proof graph drift')
    print('Reduction audit: no old mathematical theorem (delivery equation allowed) in either proof closure. No theorem cycle.')
    print('v1.4.0 joint import: 62 modules, 443 distinct public theorems (369 + 74);',
          sum(not a for a in axes.values()),'without axioms;',len(used),'source/proof closure entries; 0 forbidden dependencies.',flush=True)
    pre=top+'open RCC14\n'
    tests=data('controls.json')
    guard(len(tests)==12,'control count')
    script('FinalYes.lean',pre+''.join('example : ('+p+') := '+v+'\n' for p,v in tests.values()))
    failures={}
    for label,(p,term) in tests.items():
        (build/'FinalNo.lean').write_text(pre+'example : ¬ ('+p+') := (show ('+p+') from '+term+')\n')
        bad=call('FinalNo.lean')
        guard(bad.returncode!=0 and 'type mismatch' in bad.stdout.lower() and
              'unknown identifier' not in bad.stdout.lower(),label+' control '+bad.stdout[:250])
        failures[label]=bad.stdout.replace(str(build),'<build>')
        print('Control',label,': witness accepted, opposite type rejected')
    return dict(axioms=axes,controls=failures,kernel=graph,graph=stable)
