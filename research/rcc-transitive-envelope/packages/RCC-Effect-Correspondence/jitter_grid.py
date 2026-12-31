"""Second path: exhaustive phase search by explicit possible sample sets.
No physical time scale. Missing frames can be chosen adversarially."""
from itertools import product
from observe import check
def grid():
    passed=failed=0
    for p,j,m,w in product(range(1,10),range(6),range(4),range(1,46)):
        def hit(a):
            run=0
            for x in range(0,a+w+p,p):
                inside=all(a<r<a+w for r in range(x,x+j+1))
                run=run+1 if inside else 0
                if run>m:return True
            return False
        # Test two periods of start offsets; the Lean proof quantifies all.
        found=all(hit(a) for a in range(2*p))
        check(found==(w>(m+1)*p+j),('gap mismatch',p,j,m,w))
        if found:passed+=1
        else:failed+=1
    # Distinct sensor failure supports and two freely varying sample times.
    # A 2-bit timing set for each sensor selects times 0,1 or both.
    tested=0
    for p,q,s,f in product(range(1,4),range(1,4),range(4),range(4)):
        def times(mask):return [u for u in range(2) if mask>>u&1]
        sep=True
        for a,b in product(times(p),times(q)):
            marks=a+2*b
            admissible_quiet={z for z in range(4) if z&~f==0}
            admissible_event={z for z in range(4) if (marks&~s)&~z==0}
            if admissible_quiet&admissible_event:sep=False
        predicted=any(t==2 and not (s|f)&(1<<i) for i,t in enumerate((p,q)))
        check(predicted==sep,'mask mismatch');tested+=1
    return dict(phase_cases=passed+failed,detected=passed,can_miss=failed,fault_mask_cases=tested,disagreements=0)
if __name__=='__main__':print(grid())
