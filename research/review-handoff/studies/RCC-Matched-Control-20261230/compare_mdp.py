"""Post hoc add-on; usage: python3 -B compare_mdp.py JAVA PRISM_ROOT MAIN_RESULTS FRESH_DIR"""
import sys,json,tempfile,subprocess as sp,csv,hashlib,shutil,os,re
from pathlib import Path
import stormpy as storm
if not __debug__:raise SystemExit('Run without -O')
here=Path(__file__).resolve().parent
java,pr,base,out=[Path(x).resolve() for x in sys.argv[1:]]
out.mkdir()
h=hashlib.sha256((here/'ADDENDUM.md').read_bytes()).hexdigest()
assert h==(here/'ADDENDUM.sha256').read_text().split()[0]
names=['M','Q','E']; prop=(here/'Plant.props').read_text().splitlines()
assert prop==[f'Pmax=? [ F "{name}bad" ]' for name in names]
with tempfile.TemporaryDirectory() as td:
    for name in ['Plant.prism','Plant.props']:
        shutil.copyfile(here/name,Path(td)/name)
    cp=os.pathsep.join(str(pr/f) for f in ['lib/prism.jar','classes','','lib/*'])
    cmd=[java,'-Xmx256m','-Xss4m','--enable-native-access=ALL-UNNAMED',f'-Duser.home={td}',
         '-Djava.awt.headless=true',f'-Djava.library.path={pr}/lib','-cp',cp,'prism.PrismCL',
         'Plant.prism','Plant.props','-explicit','-const','cfg=0:127','-exportresults','data.csv:csv']
    proc=sp.run(cmd, text=True, stdout=sp.PIPE,stderr=sp.STDOUT,timeout=120,cwd=td)
    log=re.sub(r'(?m)^Hostname: .*$','Hostname: [redacted]',proc.stdout).replace(td,'<tmp>').replace(str(pr),'<prism>')
    (out/'prism.log').write_text(log)
    assert proc.returncode==0 and not re.search(r'^Error',log,re.MULTILINE)
    shutil.copyfile(Path(td)/'data.csv',out/'prism.csv')
prism={}
block=None
for items in csv.reader((out/'prism.csv').read_text().splitlines()):
    if not items or items==['cfg','Result']:continue
    if len(items)==1:
        block=names[prop.index(items[0])];continue
    i,v=int(items[0]),float(items[1])
    assert v in (0,1) and (i,block) not in prism
    prism[i,block]=int(v)
assert len(prism)==384
program=storm.parse_prism_program(str(here/'Plant.prism'))
properties=[storm.parse_property(line,program) for line in prop]
rows=[]; diagnostics=[]
for i in range(128):
    inst,queries=storm.instantiate_constants(program,{'cfg':i},properties)
    graph=storm.build_model(inst,queries)
    assert len(queries)==3 and len(graph.initial_states)==1 and graph.nr_transitions==graph.nr_choices
    ini=graph.initial_states[0]
    for label,q in zip(names,queries):
        result=storm.model_checking(graph,q)
        val=result.get_value(ini)
        assert result.get_lower_bound(ini)==val==result.get_upper_bound(ini) and val in (0.,1.)
        diagnostics.append(dict(cfg=i,states=graph.nr_states,transitions=graph.nr_transitions,
               query=str(q),result=str(result[ini])))
        rows.append(dict(cfg=i,contract=label,prism_bad=prism[i,label],storm_bad=int(val)))
(out/'storm.json').write_text(json.dumps(diagnostics,indent=1)+'\n')
# Compare only after raw runs. No RCC data is passed to model checking.
base_rows={int(r['id']):r for r in csv.DictReader((base/'B.csv').read_text().splitlines())}
assert len(base_rows)==128
for r in rows:
    for tool in ['lab','tlc','z3','glucose41']:
        value=base_rows[r['cfg']][r['contract']+'_'+tool]
        assert value in ['True','False']
        r[tool+'_bad']=int(value=='False')
    r['agree']=len({v for k,v in r.items() if k.endswith('_bad')})==1
with (out/'B-all.csv').open('w',newline='') as f:
    writer=csv.DictWriter(f,fieldnames=rows[0]);writer.writeheader();writer.writerows(rows)
v=storm.developer.info.StormVersion
summary=dict(stormpy=storm.__version__,storm=v.short_version_string(),storm_revision=v.git_revision_hash,
        prism=re.search(r'Version: (.+)',log).group(1),comparisons=len(rows),
        disagreements=sum(not r['agree'] for r in rows),
        baseline_sha256=hashlib.sha256((base/'B.csv').read_bytes()).hexdigest(),
        safe={k:{t:sum(not r[t+'_bad'] for r in rows if r['contract']==k) for t in ['lab','tlc','z3','glucose41','prism','storm']} for k in names})
(out/'summary.json').write_text(json.dumps(summary,indent=1)+'\n')
print(json.dumps(summary,indent=1))
