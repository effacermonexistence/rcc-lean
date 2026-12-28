"""Build the 21 follow-up modules against the original 25, in one Lean environment."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

B = Path(__file__).resolve().parent
ROOT = B.parent
STAGES = {'RCC-Four-Only':24, 'RCC-Observer':71, 'RCC-Embedding':44, 'RCC-Sync':43}

def require(cond, message):
    if not cond:
        raise SystemExit('Boundary verification failed: '+message)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def load(path):
    return json.loads((B/path).read_text(encoding='utf-8'))

def values(s):
    return sorted({x.strip() for x in s.split(',') if x.strip()})

def audit(build, lean, env, previous, allowed, experiment=False):
    stages = load('SOURCES.json')
    require(list(stages)==list(STAGES), 'stage inventory')
    files = {m:build/(m+'.lean') for m in previous}
    require(len(files)==25, 'historical module count')
    def call(*args):
        return subprocess.run([lean,'-DwarningAsError=true',*args],cwd=build,env=env,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    def good(*args):
        r=call(*args)
        if r.returncode: raise SystemExit(r.stdout)
        return r.stdout
    for name,stage in stages.items():
        count=0
        for row in stage['modules']:
            mod=row['module']
            require(mod not in files and re.fullmatch('[A-Za-z0-9]+',mod),'duplicate or invalid module '+mod)
            f=B/'lean'/(mod+'.lean')
            code=f.read_text()
            if not experiment:
                require(row['sha256']==digest(f),mod+' changed')
                parent=code.replace('import RCCRounds','import CountLemma') if mod=='CapacityTest' else code
                require(hashlib.sha256(parent.encode()).hexdigest()==row['source_sha256'],mod+' source lineage')
            clean=re.sub(r'/-.*?-/|--[^\n]*','',code,flags=re.S)
            require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern|partial|opaque|elab|macro|set_option)\b|#(?!print axioms)',clean),mod+' prohibited syntax')
            imports=re.findall(r'^import (\S+)$',clean,re.M)
            require(set(imports)<=files.keys(),mod+' unknown import')
            thms=len(re.findall(r'^theorem ',clean,re.M))
            require(thms==row['count'],mod+' statement count')
            (build/f.name).write_bytes(f.read_bytes())
            good('-o',mod+'.olean',f.name)
            require((build/(mod+'.olean')).is_file() and digest(f)==digest(build/f.name),'build '+mod)
            print('Checked',mod,digest(f),thms,'public declarations')
            files[mod]=f
            count+=thms
        require(count==STAGES[name],name+' count')
    require(len(files)==46 and set((B/'lean').glob('*.lean'))=={f for m,f in files.items() if m not in previous},'module coverage')

    index=load('theorems.json')
    require(len(index)==331,'joint inventory size')
    declared={}
    roots=set()
    private=[]
    for m,f in files.items():
        code=f.read_text()
        ns,=re.findall(r'^namespace (\S+)$',code,re.M)
        public=[]
        for match in re.finditer(r'^(?:(private|noncomputable) )?(theorem|def|abbrev|structure|inductive) (\w+)',code,re.M):
            full=ns+'.'+match[3]
            if match[1]=='private':
                private.append((m,full))
                continue
            require(full not in roots,'duplicate '+full)
            roots.add(full)
            if match[2]!='theorem':continue
            public.append(full)
            line=1+code.count('\n',0,match.start())
            require(index[full][1]==line and (ROOT/index[full][0]).read_bytes()==f.read_bytes(),'source map '+full)
            declared[full]=m
        require(public==re.findall(r'^#print axioms (\S+)$',code,re.M),'proof inventory '+m)
    require(set(index)==set(declared),'joint index mismatch')
    for heading,items in load('paper-map.json').items():
        require(heading in (ROOT/'paper/rcc.tex').read_text() and items and set(items)<=declared.keys(), 'paper map: '+heading)
    top=''.join('import '+m+'\n' for m in files)
    def evaluate(filename,txt):
        (build/filename).write_text(txt,encoding='utf-8')
        return good(filename)
    raw=evaluate('ReleaseJoint.lean',top+''.join('#print axioms '+n+'\n' for n in declared))
    print(raw,end='')
    axioms={}
    for n in declared:
        hits=list(re.finditer("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",raw))
        require(len(hits)==1,'missing/duplicate axiom report: '+n)
        axioms[n]=values(hits[0][1] or '')
        require(set(axioms[n])<=allowed,n+' nonstandard dependency')

    # A separate Lean reader, never imported by a proof, follows actual constants.
    scan=evaluate('ReadRelease.lean','import Lean\n'+top+
        'def proofModules : List String := '+json.dumps(list(files))+'\n'+(B/'inspect.txt').read_text())
    graph={}
    for line in scan.splitlines():
        if not line.startswith('RCCDEP|'):continue
        _,mod,name,kind,uses,axs=line.split('|')
        require(name not in graph and mod in files,'environment inventory '+name)
        graph[name]=dict(module=mod,kind=kind,uses=values(uses),axioms=values(axs))
    for mod,name in private:
        key,=[k for k in graph if k.startswith('_private.'+mod+'.') and k.endswith('.'+name)]
        roots.add(key)
    for name,m in declared.items():
        info=graph[name]
        require(info['kind']=='theorem' and info['module']==m and info['axioms']==axioms[name],name+' reader mismatch')
    todo=list(roots|{n for n,v in graph.items() if v['kind']=='theorem'})
    seen=set()
    while todo:
        n=todo.pop()
        if n in seen:continue
        require(n in graph,'unresolved logical dependency: '+n)
        seen.add(n)
        require(graph[n]['kind'] not in ('axiom','opaque') and set(graph[n]['axioms'])<=allowed,n+' outside allowlist')
        todo.extend(graph[n]['uses'])
    for n,x in graph.items():
        x['in_source_or_proof_closure']=n in seen
        if x['kind']=='axiom' or not set(x['axioms'])<=allowed:
            require(n not in seen and x['kind'] in ('definition','axiom') and
                    re.search(r'\._(cstage\d+|elambda_\d+|spec_\d+)(\.|$)',n),'unclassified artifact '+n)
    print('v1.3.0 joint import: 46 modules, 331 distinct public theorems (149 + 182);',
          sum(not x for x in axioms.values()),'without axioms;',len(seen),'source/proof closure entries; 0 forbidden dependencies.',flush=True)
    pre=top+'''open RCC.Audit RCC.FourCheck RCC.Observer RCC.Observer.Work RCC.Observer.Calibration
open RCC.Observer.Compression RCC.Observer.Robustness RCC.Observer.Results
open RCC.Fidelity (Reconstruct)
open RCC.Sync RCC.Sync.Line RCC.Sync.Neighbor RCC.Sync.Wave
'''
    tests=load('controls.json')
    require(len(tests)==33,'paired control inventory')
    evaluate('BoundaryPositive.lean',pre+''.join(f'example : ({p}) := {term}\n' for p,term in tests.values()))
    failures={}
    for label,(p,term) in tests.items():
        (build/'Reject.lean').write_text(pre+f'example : ¬ ({p}) := {term}\n')
        r=call('Reject.lean')
        require(r.returncode!=0 and 'type mismatch' in r.stdout.lower() and 'unknown identifier' not in r.stdout.lower(),label+': '+r.stdout[:500])
        failures[label]=r.stdout.replace(str(build),'<build>')
        print('Control',label,': witness accepted, opposite type rejected')
    for stage in stages.values():
        script=B/'checks'/stage['checks']
        require(script.parent==B/'checks' and digest(script)==stage['checks_sha256'],'enumerator '+str(script.name))
        print('Enumerating',script.name,flush=True)
        subprocess.run([sys.executable,'-B',str(script)],cwd=build,check=True)
    if not experiment:
        require(axioms==load('evidence/axioms.json'),'axiom manifest changed')
    return {'axioms':axioms,'controls':failures,'kernel':graph}
