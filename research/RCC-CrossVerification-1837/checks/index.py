from pathlib import Path
import json,hashlib,sys,re
base=Path(__file__).resolve().parents[1]
def hashfile(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def rows(files):
 out={}
 for p in files:
    text=p.read_text()
    bare=re.sub(r'/-.*?-/|--[^\n]*','',text,flags=re.S)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_cmd|run_tac|implemented_by|extern|opaque|partial)\b',bare),p
    stack=[]
    for n,line in enumerate(text.splitlines(),1):
        if line.startswith('namespace '):stack.append(line.split()[1])
        if line.startswith('end '):assert stack.pop()==line.split()[1]
        m=re.match(r'^(noncomputable )?(def|structure|theorem|abbrev) (\w+)',line)
        if m:
            name='.'.join(stack+[m[3]])
            assert name not in out
            out[name]={'kind':m[2],'file':p.name,'line':n,'sha256':hashfile(p)}
    assert not stack
 return out
def generate(files,out,imports,name):
 d=rows(files)
 text=''.join('import '+m+'\n' for m in imports)
 if name.endswith('437'):text='module\n'+text.replace('import ','public import ')+'@[expose] public section\n'
 text+=''.join('#print axioms '+n+'\n' for n in d)
 (out/(name+'.lean')).write_text(text)
 return d
def report(d,log,to):
 allowed={'propext','Classical.choice','Quot.sound'}
 assert not any(x in log for x in ['sorryAx','error:','declaration uses','warning:'])
 for n,item in d.items():
    line,=[x for x in log.splitlines() if x.startswith("'"+n+"' ")]
    if line.endswith('does not depend on any axioms'):ax=[]
    else:
        assert 'depends on axioms: [' in line and line.endswith(']'),line
        ax=sorted(line.split('[')[-1][:-1].split(', '))
    assert set(ax)<=allowed,(n,ax)
    item['axioms']=ax
 to.write_text(json.dumps(d,sort_keys=True,indent=1)+'\n')
 for prefix in ['Wire.','Cross.']:
    items=[x for n,x in d.items() if n.startswith(prefix)]
    print(prefix,'named',len(items),'theorems',sum(x['kind']=='theorem' for x in items),'no axioms',sum(not x['axioms'] for x in items),'unexpected deps 0')
