from itertools import product
from pathlib import Path
import subprocess
# Enumerate every nonempty family of masks independently for each world.
def bits(k):
    return [i for i in range(8) if k>>i & 1]
families=[bits(k) for k in range(1,256)]
def reports(x,F):
    return sum(1<<r for r in range(8) if any(all(r>>i&1==x>>i&1 for i in range(3) if not f>>i&1) for f in F))
out=[[reports(x,F) for F in families] for x in range(8)]
count=conflict=0
for i,F in enumerate(families):
    for j,H in enumerate(families):
        cover={f|h for f in F for h in H}
        expected=[any(x&u==x for u in cover) for x in range(8)]
        for a,b in product(range(8),repeat=2):
            actual=bool(out[a][i]&out[b][j])
            if actual!=expected[a^b]: raise ValueError((F,H,a,b))
            count+=1
            conflict+=actual
print('transcript vs coverage',count,'overlapping',conflict)
for label,F in [('fixed',[0,1,2,4]),('rotating',list(range(8)))]:
    bad,good=bits(reports(0,F)),bits(reports(7,F))
    print(label,'bad',bad,'good',good)
    if (set(bad)&set(good))!=(set() if label=='fixed' else set(range(8))): raise ValueError(label)
controls=[
 'example : (panel true).Exact := fixed',
 'example : (panel true).Sound majority := by exact (Classical.choose_spec fixed).1',
 'example (g) (h : (panel true).Sound g) : g () (fun _ => true) := unanimous h']
for i,c in enumerate(controls):
    p=subprocess.run(['lean','--stdin'],input='import Gate\nopen Review\n'+c+'\n',text=True,capture_output=True)
    if p.returncode==0 or 'type mismatch' not in p.stdout.lower(): raise ValueError(p.stdout+p.stderr)
    print('rejected ill-typed proof',i+1)
