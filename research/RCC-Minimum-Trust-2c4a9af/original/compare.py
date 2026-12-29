"""Offline calibration for bounded integer data. No inference outside the sample."""
import csv,sys
from itertools import product,combinations_with_replacement

def evaluate(rows):
    if not rows or any(min(x,y)<0 for x,y in rows):raise ValueError('nonnegative scores and counts required')
    rev=max(f-g for x,f in rows for y,g in rows if x<=y)
    e=(1+rev)//2
    pred={i:max([0]+[f-e for s,f in rows if s<=i]) for i,_ in rows}
    return rev,e,pred

def check():
    count=0
    for xs in combinations_with_replacement(range(3),4):
        for ys in product(range(4),repeat=4):
            rows=list(zip(xs,ys))
            r,e,p=evaluate(rows)
            brute=min(max(abs(f-a[s]) for s,f in rows) for a in combinations_with_replacement(range(4),3))
            if e!=brute or max(abs(f-p[s]) for s,f in rows)!=brute:raise ValueError(rows)
            count+=1
    print('calibration cases',count)
    count=0
    for u,n in product(range(10),range(1,11)):
        for c in range(1,n+1):
            for s in range(n+u+1):
                labels={f<c for f in range(n+1) for y in range(u+1) if f+y==s}
                expected={True} if s<c else {False} if s>=c+u else {True,False}
                if labels!=expected:raise ValueError((u,n,c,s))
                count+=1
    print('counting cases',count)
    count=0
    for outcomes in product(range(1,8),repeat=4):
        a,b,c,d=outcomes
        dominates=all(any(u & ~v==0 for u in (a,b)) for v in (c,d))
        good_tests=all(not(c & ~g==0 or d & ~g==0) or (a & ~g==0 or b & ~g==0) for g in range(8))
        if dominates!=good_tests:raise ValueError(outcomes)
        count+=1
    print('redesign comparisons',count)
if __name__=='__main__':
    if len(sys.argv)==1: check()
    else:
        with open(sys.argv[1]) as f:rows=[(int(r['score']),int(r['count'])) for r in csv.DictReader(f)]
        print('sample reversal, minimum maximum error, one fitted table',evaluate(rows))
