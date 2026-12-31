"""Finite-state cross-checks + analytical ideal RC exercise. No live hardware."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from decimal import Decimal,localcontext
from collections import Counter
import csv,json,hashlib
def check(x,msg='mismatch'):
    if not x:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def dump(p,data):p.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
def read(p):
    with p.open() as f:
        for row in csv.reader(f):yield tuple(map(int,row))

def explore(e,c,b,p,i,s,w,l):
    # Enumerate every reachable stock; enumerate release, landing
    # delay and allowed next stock, retaining max impact per successor.
    state={e:0}
    for t in range(s+w):
        nxt={}
        available=c if p==0 or (p==1 and not t%2) or (p==2 and t%3) else 0
        inflow=(3 if t==2 else 0) if i==1 else int(i==2 and not t%2)
        for level,score in state.items():
            for a in range(min(level,available)+1):
                hi=min(5,max(0,level-a-b)+inflow)
                for duration in range(l+1):
                    new=score+(a if s<=t+duration<s+w else 0)
                    for y in range(hi+1):
                        if y not in nxt or nxt[y]<new:nxt[y]=new
        state=nxt
    return max(state.values())

def windows(folder):
    total=under=max_gap=0;seen={}
    raw=read(folder/'windows.csv')
    for vals in product(range(6),range(4),range(3),range(3),range(3),range(6),range(1,4),range(3)):
        row=next(raw)
        check(row[:-2]==vals and row[-1]==row[-2],vals)
        e,c,b,p,i,s,w,l=vals
        best=explore(*vals)
        check(best==row[-1],row)
        if not l:seen[vals[:-1]]=best
        gap=best-seen[vals[:-1]]
        check(gap>=0)
        max_gap=max(max_gap,gap)
        if gap>0:under+=1
        total+=1
    check(next(raw,None) is None and total==34992)
    return dict(rows=total,lag_positive=total*2//3,underestimated_if_lag_ignored=under,
                largest_underestimate=max_gap,disagreements=0)

def blocked(m,x,y,a,b):
    # Direct event timeline. Power fault, clock fault and stuck contact
    # are distinct single initiating failures. No double fault modeled.
    power,clock,off=map(bool,(m&1,m&2,m&4))
    for fault in range(7):
        trip=[a,b]
        if fault in (1,2):trip[fault-1]=None
        if fault in (3,4):
            for j in range(2):
                if fault==(3+j if power else 3):trip[j]=0 if off else None
        if fault in (5,6):
            for j in range(2):
                if fault==(5+j if clock else 5):trip[j]=None
        for route in (0,x,y):
            # 0 both, 1 last only, 2 neither
            yield int(any(k is not None and k<=3 for k in trip[route:]))

def boards(folder):
    raw=read(folder/'boards.csv')
    count=allowed=0;stats=Counter()
    for vals in product(range(8),range(3),range(3),range(5),range(5)):
        row=next(raw)
        v=tuple(blocked(*vals))
        check(row==vals+v,vals)
        m,x,y,a,b=vals
        criterion=not x and not y and max(a,b)<=3 and bool(m&2) and bool(m&5)
        check(bool(all(v))==criterion)
        count+=1;allowed+=int(criterion)
        if criterion:stats[str(m)]+=1
    check(next(raw,None) is None and count==1800)
    return dict(layouts=count,world_route_checks=count*21,passed=allowed,by_mode=dict(stats),disagreements=0)

def curves(folder,out):
    raw=read(folder/'curves.csv')
    info=[];count=0
    with localcontext() as ctx:
        ctx.prec=68
        for r,c,v in product((800,1000,1200),(800,1000,1200),(3800,4000,4200)):
            initial=F(c*v*v,2_000_000)
            ceiling=-(-initial.numerator//initial.denominator)
            tau=r*c
            x=F(200000,tau)
            factor=1/(1+x+x*x/2+x*x*x/6)
            ideal0=Decimal(initial.numerator)/initial.denominator
            good=[];analytic=[]
            for n in range(51):
                row=next(raw)
                upper=ceiling*factor**n
                expected=(r,c,v,ceiling,factor.numerator,factor.denominator,n,int(upper<100))
                check(row==expected,(row,expected))
                value=ideal0*(-Decimal(200000*n)/tau).exp()
                check(value<=Decimal(upper.numerator)/upper.denominator+Decimal('1e-55'))
                if value<100:analytic.append(n)
                if row[-1]:good.append(n)
                count+=1
            check(good and analytic and analytic[0]<=good[0])
            info.append(dict(R_ohm=r,C_uF=c,V_mV=v,initial_uJ=str(initial),numerator=factor.numerator,
                 denominator=factor.denominator,ideal_drain_slots=analytic[0],certified_drain_slots=good[0],
                 total_slots=good[0]+5))
    check(next(raw,None) is None and count==1377)
    nominal=next(a for a in info if (a['R_ohm'],a['C_uF'],a['V_mV'])==(1000,1000,4000))
    check(nominal['total_slots']==27)
    dump(out/'sensitivity.json',info)
    return dict(rows=count,corners=len(info),nominal=nominal,latest=max(info,key=lambda x:x['total_slots']),
        earliest=min(x['total_slots'] for x in info),above_nominal=sum(x['total_slots']>27 for x in info),
        disagreements=0)
def run(folder,out):
    return dict(delivery=windows(folder),board=boards(folder),retention=curves(folder,out))

