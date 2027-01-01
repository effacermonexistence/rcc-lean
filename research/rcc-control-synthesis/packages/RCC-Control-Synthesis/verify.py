"""Offline Lean and discrete-event replay. No hardware or network."""
import sys,os,re,tempfile,json,argparse,shutil,subprocess as sp
from pathlib import Path
sys.dont_write_bytecode=True
import explore
from explore import require as check,digest,save
ROOT=Path(__file__).resolve().parent
E=ROOT/'evidence'
modules=['Drain', 'Arrival', 'Tail', 'Sink', 'Mobile', 'Capacity', 'OnlineWindow', 'Turnover', 'Switching', 'Counterviews', 'HiddenChanges', 'Integrated', 'Terminal', 'Futures', 'Merge', 'WordBudget', 'Succession', 'TimedSwap', 'Perpetual', 'Overlap', 'Pause', 'TransferCheck', 'Conservative', 'WitnessCut', 'FaultCuts', 'Charters', 'OldAuthority', 'Carousel', 'Rotation', 'SuccessionFailures', 'QuorumLab', 'Retention', 'Incumbent', 'PriorQuorums', 'Moving', 'Unbounded', 'UCB', 'Meaning', 'Origin', 'Migration', 'Bridge', 'Effect', 'Channels', 'TwinEffect', 'Repair', 'EffectTransfer', 'Tagged', 'SidePrice', 'OneSink', 'EndToEnd', 'AmbiguousPrefix', 'Belief', 'ReplayMemory', 'RecoveryLab', 'Envelope', 'ReadCut', 'SampleClock', 'FinishCut', 'Interrogate', 'SplitPlant', 'Restart', 'Meter', 'Interface', 'Calibrated', 'SplitLab', 'VersionRead', 'VersionTwins', 'UniformWindow', 'BlindFleet', 'VersionChain', 'SegmentRule', 'ScopeCut', 'LongCycle', 'LimitLab', 'Horizon', 'ConeTree', 'PromiseGap', 'DecisionSignal', 'RetryBoundary', 'SandboxBridge', 'GrowingHistory', 'VirtualRail', 'TwinLab', 'RCCBoundary', 'RCCAdoption', 'Reality', 'Team', 'Growth', 'Stop', 'Control', 'Spine', 'SevenCuts', 'OriginSpine', 'PrefixControl', 'ProtectedGrowth', 'Ladder', 'ActualCut', 'CutsAndRates']
def inventory():
    files=set()
    for line in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        sha,k=line.split('  ',1)
        p=ROOT/k
        check(k not in files and p.resolve().is_relative_to(ROOT) and not p.is_symlink() and p.is_file() and digest(p.read_bytes())==sha,k)
        files.add(k)
    check(files=={str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file() and p.name!='SHA256SUMS.txt'})
    print('Inventory PASS',len(files),flush=True)

def prove(b,out):
    env=dict(os.environ,LEAN_PATH=str(b))
    for k in ('LEAN_SYSROOT','LEAN_SRC_PATH'):env.pop(k,None)
    def lean(*args,status=0):
        r=sp.run(['lean',*args],cwd=b,env=env,timeout=420,capture_output=True)
        text=(r.stdout+r.stderr).decode()
        check(r.returncode==status,(args,text[:860]));return text
    shutil.copyfile(ROOT/'lean-toolchain',b/'lean-toolchain')
    version=lean('--version');check('version 4.19.0,' in version)
    print(version.strip(),flush=True)
    joint='import Std\n';index={}
    pinned=json.loads((ROOT/'basis.json').read_text())['files']
    anchors=json.loads((ROOT/'anchors.json').read_text())['sources']
    check(len(anchors)==7 and not set(pinned)&set(anchors))
    check(len(modules)==98 and len(pinned)==83 and set(modules)=={f.stem for f in (ROOT/'proof').glob('*.lean')},'source set')
    for m in modules:
        path=ROOT/'proof'/(m+'.lean')
        if m in pinned:check(digest(path.read_bytes())==pinned[m])
        if m in anchors:check(digest(path.read_bytes())==anchors[m]['sha256'],m)
        s=path.read_text()
        shutil.copyfile(path,b/path.name)
        notes=lean('-DwarningAsError=true','-o',m+'.olean',path.name)
        if m in ('Moving','Unbounded','Bridge','RCCBoundary','RCCAdoption'):
            check(len(notes.splitlines())==s.count('#print axioms '),m)
            check(all('axioms' in t for t in notes.splitlines()),m)
            s=re.sub(r"^#print axioms [A-Za-z0-9_.]+[ ]*$","",s,flags=re.M)
        else:check(not notes,m)
        joint+='\n'+re.sub(r'^import .*','',s,flags=re.M)+'\n'
        body=re.sub(r'/-.*?-/|--[^\n]*',lambda m:'\n'*m[0].count('\n'),s,flags=re.S)
        check(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|set_option|extern|opaque|partial|implemented_by|run_tac)\b|^\s*#',body,re.M),m)
        ns=[]
        for n,line in enumerate(body.splitlines(),1):
            if line.startswith('namespace '):ns.append(line.split()[1])
            if m=='RCCBoundary' and line=='end Model':continue
            if line.startswith('end '):check(ns.pop()==line.split()[1])
            found=re.match(r'^(theorem|lemma|def|inductive|structure|abbrev) (\w+)',line)
            if found:
                name='.'.join(ns+[found[2]])
                check(name not in index)
                index[name]=dict(source=path.name,line=n,kind=found[1],new=m not in pinned and m not in anchors)
        check(not ns)
    with (b/'Types.lean').open('w') as file:
        file.write('import CutsAndRates\n'+''.join('#check '+name+'\n' for name,v in index.items() if v['new'] and v['kind'] in ('lemma','theorem')))
    (out/'types.log').write_text(lean('-DwarningAsError=true','Types.lean'))
    checks=''.join('#print axioms '+k+'\n' for k in index)
    (b/'CheckAxioms.lean').write_text('import CutsAndRates\n'+checks)
    (b/'All.lean').write_text(joint+checks)
    modular=lean('-DwarningAsError=true','CheckAxioms.lean')
    strict=lean('--trust=0','-DwarningAsError=true','All.lean')
    check(modular==strict and len(modular.splitlines())==len(index))
    (out/'axioms.log').write_text(strict)
    extra=0;proofs=0
    for (k,v),line in zip(index.items(),strict.splitlines()):
        check(line.startswith("'"+k+"' "))
        if line.endswith('does not depend on any axioms'):ax=[]
        else:
            hit=re.search(r'depends on axioms: \[(.*)\]$',line)
            check(hit,line);ax=hit[1].split(', ')
        check(set(ax)<={'Classical.choice','Quot.sound','propext'})
        v['axioms']=ax
        if v['kind'] in ('theorem','lemma'):
            proofs+=1;extra+=int(v['new'])
    check(extra==46 and proofs==755,(extra,proofs))
    save(out/'index.json',index)
    parent=(E/'origin'/'index.json').read_text()
    check({k:dict(v,new=False) for k,v in json.loads(parent).items()}==
          {k:v for k,v in index.items() if not v['new'] and Path(v['source']).stem not in anchors},'inherited index')
    check((E/'origin'/'Reject.lean.txt').read_text().splitlines()[2:]==
          (ROOT/'Reject.lean').read_text().splitlines()[22:],'inherited controls')
    print('Matched 83 parent modules, 1278 inherited index entries, 7 archive modules and 148 inherited negatives.',flush=True)
    for f in ['Grid.lean','Reject.lean']:shutil.copyfile(ROOT/f,b/f)
    err=lean('-DwarningAsError=true','Reject.lean',status=1)
    lines=[int(v) for v in re.findall(r"^Reject.lean:(\d+):\d+: error: tactic 'decide' proved",err,re.M)]
    check(lines==list(range(3,171)) and err.count('error:')==err.count('is false')==168,err[:250])
    (out/'negative.log').write_text(err)
    check(not lean('-DwarningAsError=true','--run','Grid.lean'))
    for f in ('controllers.csv','menus.csv','deadlines.csv','rates.csv'):shutil.copyfile(b/f,out/f)
    result=explore.verify(b,out)
    save(out/'formal.json',dict(statements=proofs,additions=extra,modules=len(modules),explicit=len(index),
        negative_controls=len(lines),nonstandard=0,log_digest=digest(strict.encode())))
    print('Lean checks:',proofs,'including',extra,'added;',len(index),'explicit;',len(lines),'expected rejections')
    print('Finite checks:',result,flush=True)
    print('Controller search, menus, response times and elapsed-cost examples match.')
def main(record):
    os.umask(0o077)
    if not record:inventory()
    with tempfile.TemporaryDirectory(prefix='rcc-synthesis-') as tmp:
        b=Path(tmp);out=E/'proof' if record else b/'review';out.mkdir(mode=0o700)
        prove(b,out)
        if not record:
            check({p.name:p.read_bytes() for p in out.iterdir()}=={p.name:p.read_bytes() for p in (E/'proof').iterdir()},'replay differs')
            import render
            check(render.page(out)==(ROOT/'Sandbox.html').read_text(),'sandbox payload mismatch')
            print('Viewer payload verified.')
    if not record:inventory()
    print('PASS: conditional model only. No field certification.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--record',action='store_true',help='authoring only; refuses to overwrite proof outputs')
    main(p.parse_args().record)
