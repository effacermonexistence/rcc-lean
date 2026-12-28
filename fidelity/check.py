"""Fail closed on unmatched v1 sources, declarations, forbidden dependencies and manifest drift.
Called inside the existing root verifier, after the original modules have compiled.
"""
import hashlib, re, json, subprocess
from pathlib import Path

F=Path(__file__).resolve().parent
ROOT=F.parent
ORDER=['RCCOntology','RCCStructuralFailure','RCCConditions','RCCWitnesses','RCCInevitability',
       'RCCRecurrenceBridge','RCCFalsification','RCCQuantifierBridge','RCCAlignment']
FIELDS=set('original_source_section original_claim author_clarification previous_formal_statement actual_proven_statement original_quantifiers formal_quantifiers preserved_assumptions omitted_assumptions added_assumptions weakened_assumptions strengthened_assumptions semantic_correspondence counterexample_target counterexample_validity required_revision'.split())
DECL=re.compile(r'^(?:(private|noncomputable) )?(def|abbrev|structure|inductive|theorem) (\w+)',re.M)

def check(cond,msg):
    if not cond:
        raise SystemExit('Fidelity check failed: '+msg)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def declarations(p):
    raw=p.read_text()
    scope=re.search(r'(?m)^namespace (\S+)',raw)[1]
    starts=list(DECL.finditer(raw))
    for i,m in enumerate(starts):
        end=starts[i+1].start() if i+1<len(starts) else len(raw)
        src=re.split(r'(?m)^(?:/[-]|end\b|#print|section\b|namespace\b|open\b|variable\b)',raw[m.start():end],maxsplit=1)[0].strip()
        stmt=src.split(':=',1)[0].strip() if m[2]=='theorem' else src
        yield scope+'.'+m[3],m[1] or 'public',m[2],raw.count('\n',0,m.start())+1,src,stmt

def ledger():
    baseline={s.split('  ',1)[1]:s.split('  ',1)[0] for s in (F/'baseline/v1.0.0-SHA256SUMS.txt').read_text().splitlines()}
    rows=json.loads((F/'ledger.json').read_text())
    names={r['name']:r for r in rows}
    check(len(rows)==len(names),'duplicate ledger entry')
    allpaths={p.relative_to(ROOT).as_posix() for k in ('audit','study') for p in (ROOT/k).rglob('*.lean')}
    check(allpaths=={p for p in baseline if p.endswith('.lean')},'original source inventory')
    seen=set()
    for f in sorted(allpaths):
        p=ROOT/f
        check(sha(p.read_bytes())==baseline[f],'frozen version '+f)
        for name,vis,kind,line,src,stmt in declarations(p):
            row=names[name]
            check(FIELDS<=row.keys() and all(row[k] for k in FIELDS),name+' ledger fields')
            check(row['kind']==kind and row['visibility']==vis and stmt==row['previous_formal_statement'] and
                  sha(src.encode())==row['source_fragment_sha256'],name+' changed')
            check(any(z['path']==f and z['line']==line and z['sha256']==baseline[f] for z in row['sources']),name+' location')
            if row['counterexample_validity']!='NOT_A_COUNTEREXAMPLE':
                check(all(row['counterexample_check'][k] for k in ('A1','A2','A3','A4','task_and_environment','temporal_scope','collapse_meaning','error_vs_structural')),name+' applicability')
            seen.add((name,f))
    check(seen=={(x['name'],s['path']) for x in rows for s in x['sources']},'ledger cover')
    check(baseline['evidence/joint-verification.txt']==sha((F/'baseline/v1.0.0-joint.txt').read_bytes()),'v1.0 receipt')
    print('v1 ledger:',len(rows),'source-level entries;',len(seen),'locations;',len(allpaths),'files')
    return names

def verify(build,env,lean,old,allow):
    rows=ledger()
    new={}
    decls={}
    imports={}
    origins={**old}
    check(set(ORDER)=={p.stem for p in (F/'lean').glob('*.lean')},'new file set')
    def run(*args):
        return subprocess.run([lean,'-DwarningAsError=true',*args],cwd=build,env=env,
                              text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    for mod in ORDER:
        p=F/'lean'/(mod+'.lean')
        raw=p.read_bytes()
        code=raw.decode()
        check(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern|partial|opaque|elab|macro)\b|#(?!print axioms)',re.sub(r'/-.*?-/|--[^\n]*','',code,flags=re.S)),mod+' prohibited syntax')
        imp=re.findall(r'^import (\S+)$',code,re.M)
        check(set(imp)<=origins.keys(),mod+' import')
        for name,vis,kind,line,src,stmt in declarations(p):
            check(name not in rows and name not in decls and vis!='private','inventory '+name)
            decls[name]=(mod,line,kind,stmt)
            if kind=='theorem':new[name]=mod
        check([x for x in new if new[x]==mod]==re.findall(r'^#print axioms ([\w.]+)$',code,re.M),mod+' #print coverage')
        (build/p.name).write_bytes(raw)
        out=run('-o',mod+'.olean',p.name)
        if out.returncode:print(out.stdout)
        check(not out.returncode and (build/(mod+'.olean')).is_file() and raw==p.read_bytes(),mod)
        print('Checked',p.name,sha(raw),'imports',','.join(imp) or 'Init')
        origins[mod]=p
    for mod,p in origins.items():
        imports[mod]=re.findall(r'^import (\S+)$',p.read_text(),re.M)
    top=''.join('import '+m+'\n' for m in sorted(origins))
    def source(filename,txt):
        (build/filename).write_text(txt,encoding='utf-8')
        return run(filename)
    check(len(new)==72,'fidelity count')
    printed=source('FidelityJoint.lean',top+''.join('#print axioms '+n+'\n' for n in new))
    print(printed.stdout,end='')
    check(printed.returncode==0,'joint import')
    for name in new:
        pattern="'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        matches=list(re.finditer(pattern,printed.stdout))
        check(len(matches)==1,name+' receipt')
        deps={a.strip() for a in (matches[0].group(1) or '').split(',') if a.strip()}
        check(deps<=allow,name+' dependencies')
    # Query the imported Lean environment, not strings in proof comments.
    scan=source('ReadDependencies.lean','import Lean\n'+top+(F/'inspect.txt').read_text())
    if scan.returncode: print(scan.stdout[:1400])
    check(scan.returncode==0,'environment reader')
    graph={}
    for l in scan.stdout.splitlines():
        if not l.startswith('RCCDEP|'):continue
        _,mod,name,kind,deps,axs=l.split('|')
        ax=set(filter(None,axs.split(',')))
        check(mod in origins and name not in graph,'module or duplicate '+name)
        graph[name]={'module':mod,'kind':kind,'uses':sorted(filter(None,deps.split(','))),'axioms':sorted(ax)}
    for name in list(new)+[n for n,r in rows.items() if r['kind']=='theorem' and r['visibility']=='public']:
        check(name in graph and graph[name]['kind']=='theorem','missing theorem '+name)
    expected={n for n in new}|{n for n,r in rows.items() if r['kind']=='theorem' and r['visibility']=='public'}
    roots=set(decls)|{n for n,r in rows.items() if r['visibility']!='private'}
    for name,r in rows.items():
        if r['visibility']=='private':
            match=[n for n in graph if n.startswith('_private.'+Path(r['sources'][0]['path']).stem+'.') and n.endswith('.'+name)]
            check(len(match)==1,'private declaration: '+name)
            roots.update(match)
    check(roots<=graph.keys(),'unresolved source roots '+str(sorted(roots-graph.keys())[:4]))
    used=set()
    todo=list(roots|{n for n,item in graph.items() if item['kind']=='theorem'})
    while todo:
        n=todo.pop()
        if n not in used:
            check(n in graph,'missing dependency in source/theorem closure: '+n)
            used.add(n)
            todo.extend(graph[n]['uses'])
    # Compiler-only lambda lifting, specialization and IR proof erasure are not
    # proof dependencies. Record them; never exempt a reachable item or theorem.
    for n,row in graph.items():
        row['source_reachable']=n in used
        row['ir_only_unresolved']=[v for v in row['uses'] if v not in graph]
        if row['ir_only_unresolved']:
            check(n not in used and row['kind']=='definition' and re.search(r'\._cstage\d+',n)
                  and all(re.search(r'\._(closed|rarg|lambda|elambda|spec)',v)
                          for v in row['ir_only_unresolved']), 'unresolved non-IR dependency '+n)
        abnormal=row['kind']=='axiom' or not set(row['axioms'])<=allow
        if abnormal:
            check(n not in used and row['kind'] in ('definition','axiom') and
                  re.search(r'\._(cstage\d+|elambda_\d+|spec_\d+)(\.|$)',n) and
                  all(a in allow or a in {'lcProof','lcUnreachable'} or
                      (a in graph and graph[a]['kind']=='axiom' and a not in used and
                       re.search(r'\._(elambda_|spec_)\d+$',a)) for a in row['axioms']),
                  'nonstandard dependency: '+n+' '+str(row['axioms']))
        row['compiler_only_nonlogical']=abnormal
        if row['kind']=='theorem' and n not in roots:
            check(re.search(r'(^_private\.|\._|\.eq_|\.sizeOf_|\.match_|\.inj|\.noConfusion|\.rec|\.cases|\.below|\.brec|\.eq$|\.ne_|\.beq|\.ofNat)',n),
                  'unclassified theorem: '+n)
    check(expected<=used,'public theorem closure')
    print('Imported project environment: public theorem coverage, dependency closure and axiom allowlist OK')
    controls=[]
    for label,expr,actual in [
        ('universal-no-error','RCC.Fidelity.Error (RCC.Fidelity.slip (some true)) true','RCC.Fidelity.ordinaryError.1'),
        ('force-universal-recurrence','¬ RCC.Level.I5 (RCC.Paths.event RCC.Horizon.AllRuns)','RCC.Paths.realizedGap.2'),
        ('forbid-correct-drift','RCC.Fidelity.InferenceDrift (RCC.Fidelity.wander none)','RCC.Fidelity.driftCorrect.1'),
        ('force-causality','¬ ∃ s, RCC.Fidelity.ButFor RCC.Fidelity.openTask (RCC.Fidelity.quietRule false) s','RCC.Fidelity.causalVersionFails.2.2')]:
        good=source('Control.lean',top+'example : ('+expr+') := '+actual+'\n')
        check(good.returncode==0, label+' positive twin: '+good.stdout[:320])
        bad=source('Control.lean',top+'example : ¬ ('+expr+') := '+actual+'\n')
        check(bad.returncode!=0 and 'type mismatch' in bad.stdout.lower() and 'unknown identifier' not in bad.stdout.lower(),label+' negative control: '+bad.stdout[:350])
        controls.append(dict(label=label,expected=expr,witness=actual,positive_exit=good.returncode,
                             negative_exit=bad.returncode,negative_statement='¬ ('+expr+')',
                             diagnostic=bad.stdout.replace(str(build),'<build>')))
        print('Control',label,'witness accepted; negated type rejected')
    # Machine-readable declaration and manuscript crosswalk. Semantic
    # equivalence of prose is assessed by the reader, not by this check.
    stored=json.loads((F/'evidence/classification.json').read_text())
    check(set(stored)==set(decls),'classification coverage')
    for n,(mod,line,kind,stmt) in decls.items():
        entry=stored[n]
        check((entry['kind'],entry['line'],entry['path'])==
              (kind,line,'fidelity/lean/'+mod+'.lean'),n+' class mismatch')
    for key,obj in [('declarations',decls),('imports',imports)]:
        check(json.loads((F/'evidence'/(key+'.json')).read_text())==
              json.loads(json.dumps(obj)),key+' inventory drift')
    for key,value in json.loads((F/'paper-map.json').read_text()).items():
        check(key in (ROOT/'paper/rcc.tex').read_text(),'absent section: '+key)
        check(value and all(x in expected for x in value),'unmapped result '+key)
    print('Fidelity PASS:',len(new),'public theorems; 77 historical theorems preserved')
    return graph,imports,decls,controls
