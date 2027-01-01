"""Independent event formula, tuple identity and adversarial checks."""
import csv,sys,subprocess,json,hashlib,itertools
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def require(x,msg="mismatch"):
    if not x:raise ValueError(msg)
def digest(x):return hashlib.sha256(x).hexdigest()
def save(p,x):
    with p.open("x") as f:json.dump(x,f,sort_keys=True,indent=2);f.write("\n")
def rows(p):
    with p.open() as f:
        for line in csv.reader(f):
            r=tuple(int(q) for q in line)
            require(all(str(x)==q and x>=0 for x,q in zip(r,line)), "noncanonical decimal")
            yield r
def simulate(path):
    with (path/"trials.csv").open("xb") as f:
        subprocess.run([sys.executable,"-IB",str(ROOT/"rail.py")],cwd=path,stdout=f,check=True,timeout=180)

def oracle(inputs):
    mode,q,d,a,b,s,r=inputs
    end=s+r
    old=q==1 and (d<end or mode==5)
    sample=d+a
    observed=not(mode==2 and s<=sample)
    bit=int(old and mode!=3 and observed)
    permission=(0<s if mode==4 else sample<s)
    tx=sample if observed and not bit and permission else None
    if mode==1 and sample>0 and s>0:tx=0
    delivered=tx is not None and tx+b<end
    return (s,end,d+1 if old else 0,sample+1 if observed else 0,bit,
            tx+1 if tx is not None else 0,tx+b+1 if delivered else 0,end+1 if mode==6 else 0)

def panel(r):return (r[0],r[3],r[4],r[5])
def count(r):return sum(int(r[i]>0) for i in (2,6,7))
def checkrow(spec,obs,v):
    require(len(obs)==15 and len(v)==12)
    require(spec==obs[:7]==v[:7],"case keys")
    log=obs[7:]
    std=oracle((0,)+spec[1:])
    require(log==oracle(spec),("event order",spec))
    s,r=spec[-2:]
    good=count(log)<=1 and log[5]<=s and max(log[2],log[6])<=s+r and not log[7]
    want=(log==std,panel(log)==panel(std),good,count(log),count(std))
    require(want==v[7:],("checker",spec,want,v[7:]))
    if spec[0]==0:
        require(good and log==std)
    return want

def recertify(b,out,cases,lean):
    # Compile only fixed templates and bounded decimal integers, never strings
    # copied from any untrusted external source.
    lines=["import TwinLab","open VirtualRail TwinLab"]
    def term(xs):
        require(all(type(x)==int and 0<=x<100 for x in xs))
        return "⟨"+",".join(map(str,xs))+"⟩"
    for spec,log,v in cases:
        i,q,*a=spec
        c="⟨"+("true" if q else "false")+","+term(a)[1:]
        lines.append("-- mode "+str(i))
        lines.append("example : let c : Case := "+c+"; let l : Log := "+term(log)+
            "; (accepts c l, monitorOK c l, obeys c l, effectCount l) = ("+
            ", ".join([str(bool(x)).lower() for x in v[:3]]+[str(v[3])])+") := by decide +kernel")
        if v[0]:
            lines.append("example : valid "+c+" "+term(log)+" := (checked _ _ (by decide +kernel)).1")
    code="\n".join(lines)+"\n"
    (b/"Fixtures.lean").write_text(code)
    require(not lean("-DwarningAsError=true","Fixtures.lean"),"kernel fixtures")
    (out/"fixtures.lean.txt").write_text(code)
    return len(cases)
def verify(b,out,lean):
    labels=["reference","timeout","shared_power","false_clear","stale_grant","residual_violation","extra_route"]
    fields=["tested","full_match","panel_match","violations","duplicates","panel_missed_violation","signal_absent","stop_violation","late_effect"]
    stats={s:dict.fromkeys(fields,0) for s in labels}
    inputs=itertools.product(range(7),range(2),range(5),range(4),range(3),range(9),range(3))
    checked=[];examples=[]
    targets=[(1,1,2,1,4,0),(1,2,1,0,2,1),(1,2,1,0,2,0),(0,1,1,0,2,1),(0,1,1,1,3,0),(0,1,1,1,3,1)]
    for spec,obs,v in zip(inputs,rows(b/"trials.csv"),rows(b/"verdicts.csv"),strict=True):
        matches,same,good,num,_=checkrow(spec,obs,v)
        i=spec[0];s,r=spec[-2:]
        flags=[True,matches,same,not good,num>1,same and not good,not obs[10],obs[12]>s,max(obs[9],obs[13],obs[14])>s+r]
        for k,z in zip(fields,flags,strict=True):stats[labels[i]][k]+=int(z)
        if spec[1:] in targets:
            checked.append((spec,obs[7:],v[7:]))
            examples.append(dict(mode=labels[i],parameters=spec[1:],log=obs[7:],verdicts=v[7:]))
    require(len(checked)==42)
    require(all(x["tested"]==3240 for x in stats.values()))
    require(stats["reference"]["full_match"]==3240 and stats["reference"]["violations"]==0)
    require(stats["extra_route"]["panel_missed_violation"]==3240)
    require(all(stats[m]["full_match"]<3240 for m in labels[1:]))
    sample=recertify(b,out,checked,lean)
    save(out/"examples.json",examples)
    anomalies=0;compared=0;newFails=0
    for spec,row in zip(itertools.product(range(17),range(18),range(2)),rows(b/"horizons.csv"),strict=True):
        h,d,v=spec;at_h=None if h<d else v
        wanted=(h,d,v,at_h!=1,at_h==0,v==0)
        require(row==wanted,(row,wanted))
        anomalies+=v*row[3]
        newFails+=v*row[4]
        compared+=1
    require((compared,anomalies,newFails)==(612,153,0))
    summary=dict(variant_counts=stats,plant_rows=22680,reference=3240,negative_variants=19440,
                 recertified_examples=sample,horizon_rows=compared,timeout_duplicates=anomalies,
                 settled_duplicates=newFails,rows=22680+compared,disagreements=0)
    save(out/"summary.json",summary)
    return {k:v for k,v in summary.items() if k!="variant_counts"}
