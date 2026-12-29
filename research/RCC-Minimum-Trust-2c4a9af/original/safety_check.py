from functools import lru_cache
from subprocess import run
@lru_cache(None)
def worst(l,w,r):
    if l:
        return 1+max(worst(a,b,r) for a in range(l) for b in range(w+r+1))
    return 0 if not w else 1+max(worst(0,b,r) for b in range(w))
count=0
for l in range(10):
    for w in range(15):
        for r in range(8):
            if worst(l,w,r)!=l*(1+r)+w: raise ValueError((l,w,r))
            count+=1
print('lease exact maxima',count,'example',worst(2,3,2))
for claim in ['budget 2 ⟨2,3⟩ ≤ 8','step 2 ⟨0,0⟩ ⟨0,1⟩','step 2 ⟨1,0⟩ ⟨1,0⟩']:
    a=run(['lean','--stdin'],input='import Design\nopen Lease\nexample : '+claim+' := by simp [budget,step]\n',text=True,capture_output=True)
    if a.returncode==0 or 'false' not in a.stdout.lower(): raise ValueError(a.stdout)
print('lease negative controls',3)
