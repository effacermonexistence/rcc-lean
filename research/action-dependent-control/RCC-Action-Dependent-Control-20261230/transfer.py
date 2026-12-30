"""Synthesize a separating physical test for a finite report-interface change.
Input: {before:{label:[[state,ticks,harm],...]},after:{label:[...]}}.
A mismatch exhibits a possible loss of portability, NOT actual unsafe behavior.
No physical actuation. No oracle, named predicates, network or model calls.
"""
import sys,json,itertools
from collections import Counter
def transfer(obj):
    if set(obj)!={'before','after'}:raise ValueError('expected before,after')
    p,q=obj['before'],obj['after']
    if not all(type(x)==dict and x for x in (p,q)):raise ValueError('nonempty report dictionaries')
    st=set();locked=set()
    for side in [p,q]:
        for z,cell in side.items():
            if not isinstance(cell,list) or type(z)!=str:raise ValueError('invalid report')
            for s,t,h in cell:
                if type(s)!=str or not s or type(t)!=int or type(h)!=int or min(t,h)<0:
                    raise ValueError('state:string, balances:natural numbers')
                st.add(s)
                if side is p and t==0:locked.add(s)
    minima={y:{} for y in p}
    for y,cell in p.items():
        for s,t,h in cell:
            a,b=minima[y].get(s,(t,h));minima[y][s]=[min(a,t),min(b,h)]
    decisions=[];good=True
    for z,cell in q.items():
        viable=[];reject={}
        for y,table in minima.items():
            for s,t,h in cell:
                if s in locked:continue
                missing=table.get(s)
                if missing is None or t<missing[0] or h<missing[1]:
                    reject[y]=dict(at=[s,t,h],requires=missing,failed='missing state' if missing is None else
                           'time' if t<missing[0] else 'harm')
                    break
            else:viable.append(y)
        if not viable:good=False
        decisions.append(dict(new_report=z,old_compatible=viable,rejected=reject))
    # A deterministic finite separator. Results for old reports are menu actions,
    # NOT a claim that all these account combinations previously occurred.
    witness={y:{s:table[s] for s in sorted(table) if s not in locked} for y,table in minima.items()}
    return dict(universal_transfer=good,forced_quiet=sorted(locked),cells=decisions,
                separating_machine_if_rejected=None if good else dict(
                    semantics='choose one action per report. Forced states are locked; absent action/state is blocked. Each entry charges [ticks,harm] then stops.',
                    actions=witness))
def check():
    states=['a','b']
    def layouts():
        # Up to two independently supported budgets per state.
        for zones in itertools.product([[],[(0,3)],[(1,3),(3,1)],[(2,2)]],repeat=2):
            yield [[x,t,h] for x,l in zip(states,zones) for t,h in l]
    counts=Counter()
    for i,j,c in itertools.product(layouts(),repeat=3):
        obj={'before':{'u':i,'v':j},'after':{'u':c,'v':[]}}
        got=transfer(obj)
        quiet=set(got['forced_quiet'])
        # Direct enumeration of unit-action test outcomes in the theorem
        # (enough to try 1..4 and 0..4 for these inputs, all budgets <=3).
        def ok(y,x,t,h):
            if x in quiet:return True
            for d in range(1,5):
                for b in range(5):
                    if (d>t or b>h) and all(d<=r and b<=s for k,r,s in y if k==x):return False
            return True
        check0=any(all(ok(y,*u) for u in c) for y in [i,j])
        assert got['universal_transfer']==check0
        if not check0:
            a=got['separating_machine_if_rejected']['actions']
            def accepts(l):
                return any(all(x in quiet or (x in y and 1<=y[x][0]<=t and y[x][1]<=h)
                               for x,t,h in l) for y in a.values())
            assert accepts(i) and accepts(j) and not accepts(c)
        counts['transfer' if check0 else 'separated']+=1
    print(json.dumps(counts,sort_keys=True))
if __name__=='__main__':
    if sys.argv[1:]==['--check']:
        if not __debug__:raise RuntimeError('assertions disabled')
        check()
    else:
        print(json.dumps(transfer(json.load(sys.stdin)),ensure_ascii=False,indent=2))
