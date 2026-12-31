"""Finite history check of the separate deadline/observation argument.
Enumerate reports independently by column and intersect their admissible sets.
A world with one hidden job starts visibly busy at D, persists; another is empty.
"""
import itertools as it, json,sys
from functools import lru_cache
from pathlib import Path
from netlist import check
@lru_cache(None)
def possibilities(n,true,g,f):
    mask=(1<<n)-1
    return {r for r in range(mask+1) if ((r & ~true).bit_count()<=f and (true & ~r).bit_count()<=g)}
def audit():
    count=0;both=0;mismatch=0;examples=[]
    for n in range(1,7):
        quiet=(1<<n)-1
        for ages in it.combinations_with_replacement(range(4),n):
            for D in (1,2,3,4):
                for f,g in it.product(range(min(n,2)+1),repeat=2):
                    empty=possibilities(n,quiet,g,f)
                    first=None;overlap=True
                    for W in range(9):
                        # Bit 1 = quiet; only false-quiet faults needed on fresh
                        # busy sensors, only false-busy faults on the empty trace.
                        truth=sum(int(W-a<D)<<i for i,a in enumerate(ages))
                        full=possibilities(n,truth,g,f)
                        overlap=overlap and bool(empty & full)
                        if not overlap and first is None:first=W
                        strong=(sum(D+a<=W for a in ages)>f+g)
                        if strong==overlap:mismatch+=1
                        count+=1;both+=int(overlap)
                    want=None if f+g>=n else D+ages[f+g]
                    check(want==first)
                    if D==4 and f==g==1 and ages in ((0,0),(0,0,1),(0,1,2,3)):
                        examples.append(dict(ages=list(ages),D=D,f=f,g=g,minW=first))
    check(mismatch==0)
    return dict(deadline_cases=count,overlap=both,disjoint=count-both,disagreements=mismatch,examples=examples)
if __name__=='__main__':print(json.dumps(audit(),indent=2))
