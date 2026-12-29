"""Finite threshold check independent of the RCC analytical formula.
Minimize worst number of trials for a game with K=4, or report >T.
First upper-bound arbitrary performance by allowing ideal feedback and
no physical checks against a fixed all-one external stream. Giving the
planner a larger v never restricts the target. For the converse use the
actual cyclic policy, checking votes at every pre-trial state for 67.
No access to a future verdict in either search."""
import json
from functools import lru_cache
assert __debug__
def check(T,a,b,construct):
    @lru_cache(None)
    def play(t,g,belief):
        # Each pair gives target and switches spent, with dominated copies discarded.
        if g>=10:return True
        if t>=T:return False
        m=t-g
        if construct and a==2:
            n=7+12*g
            # Both possible bit reports must decode even at this prefix.
            for k in range(min(n,m)+1):
                if 2*k>n or 2*(n-k)<=n:return False
        cap=(a*g+b*m)//4
        current=set(belief)
        # Change immediately before the trial; duplicates collapse. A lower
        # cost copy of the identical last target admits all later paths.
        current.update((y,s+1) for j,s in belief if s<cap for y in range(4) if y!=j)
        floor={}
        for j,s in current:floor[j]=min(s,floor.get(j,s))
        # Information after a guess is just its success bit.
        for move in ([m%4] if construct else sorted(floor,key=floor.get)):
            viable=True
            for hit in [False,True]:
                after=tuple(sorted((j,s) for j,s in floor.items() if (j==move)==hit))
                if after and not play(t+1,g+hit,after):
                    viable=False;break
            if viable:return True
        return False
    result=play(0,0,tuple((i,0) for i in range(4)))
    states=play.cache_info().currsize
    play.cache_clear()
    return dict(wins=result,states=states)
out={}
for a,b,guess in [(1,0,19),(1,1,40),(2,1,67)]:
    out[str(guess)]={'a':a,'b':b}
    for t in [guess-1,guess]:
        row={k:check(t,a,b,flag) for k,flag in [('ideal',False),('cyclic',True)]}
        assert all(z['wins']==(t>=guess) for z in row.values()),row
        out[str(guess)][str(t)]=row
print(json.dumps(out,indent=1))

