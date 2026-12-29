"""Additional scope and quantifier audit. Runs after v1.3.0, never in place of it."""
from pathlib import Path
import json, re, hashlib, subprocess

BASE=Path(__file__).resolve().parent
ROOT=BASE.parent
ORDER=['RCCPersistence','RCCRunSize','RCCNullRecurrence','RCCCounts']

def guard(ok,reason):
    if not ok: raise SystemExit('Scope audit: '+reason)

def data(name):
    return json.loads((BASE/name).read_text(encoding='utf-8'))

def digest(f): return hashlib.sha256(f.read_bytes()).hexdigest()

def check_map(index):
    inv=data('inventory.json')
    cases=data('countermodels.json')
    ids={c['id']:c for c in cases}
    guard(len(ids)==len(cases)==85,'register size')
    byname={}
    for row in cases:
        guard(set(row['premise_audit'])=={'A1','A2','A3','A4'} and
              all(row['premise_audit'].values()) and
              isinstance(row['tested_foundation_directly'],bool) and
              all(v for k,v in row.items() if k!='tested_foundation_directly'),row['id']+' incomplete')
        guard(row['id'] in (BASE/'COUNTERMODELS.md').read_text(),row['id']+' missing table row')
        for n in row['basis']:
            guard(n in index or n in {'RCC.Active.unasked','experiments/route-memory/README.md'},n+' witness')
            byname.setdefault(n,[]).append(row['id'])
    prior=json.loads((ROOT/'fidelity/ledger.json').read_text())
    guard(all(x['name'] in byname for x in prior if x['counterexample_validity']!='NOT_A_COUNTEREXAMPLE'),'legacy case missing')
    guard(set(inv)==set(index),'inventory scope')
    table=(BASE/'INDEX.md').read_text()
    for name,(fp,line) in index.items():
        row=inv[name]
        file=ROOT/fp
        guard(row['cases']==byname.get(name,[]) and row['path']==fp and row['line']==line and
              row['file_sha256']==digest(file),name+' lineage')
        guard(f'[`{name}`](../{fp}#L{line})' in table,name+' index')
        guard(file.read_text().splitlines()[line-1].split()[:2]==['theorem',name.split('.')[-1]],name+' position')
    text=(ROOT/'paper/rcc.tex').read_text()
    for claim,names in data('paper-map.json').items():
        guard(claim in text and names and set(names)<=set(index),claim)
    src=data('source.json')
    for doc in ['scope/README.md','scope/README.ko.md','paper/rcc.tex','SEMANTIC_FIDELITY_AUDIT.md','SEMANTIC_FIDELITY_AUDIT.ko.md']:
        words=(ROOT/doc).read_text()
        guard(src['recurrence'] in words and all('Q'+str(i) in words for i in range(1,8)),doc+' scope')
    print('Scope concordance: 369 locations; 85 case/control rows; A1-A4, event, claim and source fields present.')
    print('Text checks verify references and coverage, not the proposed semantic interpretation.')

def verify(build,lean,env,old,allow):
    def call(*args):
        return subprocess.run([lean,'-DwarningAsError=true',*args],cwd=build,env=env,
            text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    def run(*args):
        res=call(*args)
        if res.returncode:raise SystemExit(res.stdout)
        return res.stdout
    index=data('theorems.json')
    guard(len(index)==369 and len(old['axioms'])==331,'unexpected base')
    guard(set(ORDER)=={p.stem for p in (BASE/'lean').glob('*.lean')},'modules')
    check_map(index)
    prior=sorted({row['module'] for row in old['kernel'].values()})
    guard(len(prior)==46,'legacy import set')
    new=[]
    sources=set()
    for m in ORDER:
        p=BASE/'lean'/(m+'.lean')
        code=p.read_text()
        clean=re.sub(r'/-.*?-/|--[^\n]*','',code,flags=re.S)
        guard(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern|partial|opaque|elab|macro|set_option)\b|#(?!print axioms)',clean),'forbidden in '+m)
        guard(set(re.findall(r'^import (\S+)$',clean,re.M))<=set(prior),m+' imports')
        ns,=re.findall(r'^namespace (\S+)$',code,re.M)
        named=[ns+'.'+s for s in re.findall(r'^theorem (\w+)',code,re.M)]
        sources.update(ns+'.'+s for s in re.findall(r'^(?:noncomputable )?(?:def|abbrev|structure|inductive|theorem) (\w+)',code,re.M))
        guard(named==re.findall(r'^#print axioms (\S+)$',code,re.M),m+' axiom coverage')
        (build/p.name).write_bytes(p.read_bytes())
        run('-o',m+'.olean',p.name)
        guard(digest(build/p.name)==digest(p) and (build/(m+'.olean')).is_file(),m+' build')
        print('Checked',m,digest(p),len(named),'public declarations')
        prior.append(m)
        new+=named
    guard(len(new)==38 and len(set(new)|set(old['axioms']))==369 and
          set(index)==set(new)|set(old['axioms']),'declarations')
    top=''.join('import '+m+'\n' for m in prior)
    def script(n,content):
        (build/n).write_text(content)
        return run(n)
    out=script('ScopeJoint.lean',top+''.join('#print axioms '+n+'\n' for n in index))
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
    scan=script('ScopeRead.lean',header+(ROOT/'boundary/inspect.txt').read_text())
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
    print('v1.3.1 joint import: 50 modules, 369 distinct public theorems (331 + 38);',
          sum(not a for a in axes.values()),'without axioms;',len(used),'source/proof closure entries; 0 forbidden dependencies.',flush=True)
    pre=top+'open RCC.Temporal RCC.Paths RCC.Horizon RCC.Level RCC.Persistence RCC.RunSize RCC.NullRecurrence RCC.Counts\n'
    tests=data('controls.json')
    guard(len(tests)==12,'control count')
    script('ScopeYes.lean',pre+''.join('example : ('+p+') := '+v+'\n' for p,v in tests.values()))
    failures={}
    for label,(p,term) in tests.items():
        (build/'ScopeNo.lean').write_text(pre+'example : ¬ ('+p+') := '+term+'\n')
        bad=call('ScopeNo.lean')
        guard(bad.returncode!=0 and 'type mismatch' in bad.stdout.lower() and
              'unknown identifier' not in bad.stdout.lower(),label+' control '+bad.stdout[:250])
        failures[label]=bad.stdout.replace(str(build),'<build>')
        print('Control',label,': witness accepted, opposite type rejected')
    return dict(axioms=axes,controls=failures,kernel=graph)
