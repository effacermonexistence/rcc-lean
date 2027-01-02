"""Finite lineage synthesis. Neither an execution cap nor a work horizon is an input."""
from pathlib import Path
from itertools import product, combinations_with_replacement
import csv,json,sys
from functools import lru_cache

def check(x,msg):
    if not x:raise ValueError(msg)

def closure(menu,roots):
    used=set(roots)
    while True:
        more=used|{k for x in used for _,children in menu[x] for k in children}
        if more==used:return sorted(used)
        used=more

def solve(menu,roots):
    types=closure(menu,roots)
    rows=[dict.fromkeys(types,0)]
    for _ in range(len(types)+1):
        v=rows[-1]
        rows.append({i:max([v[i]]+[a+sum(v[j] for j in l) for a,l in menu[i]]) for i in types})
    gain=[i for i in types if rows[-1][i]>rows[-2][i]]
    @lru_cache(None)
    def tree(x,n):
        if n==0 or rows[n][x]==0:return []
        if rows[n][x]==rows[n-1][x]:return tree(x,n-1)
        for a,u in menu[x]:
            if rows[n][x]==a+sum(rows[n-1][y] for y in u):
                return [[x,a,list(u)]]+[q for y in u for q in tree(y,n-1)]
        raise ValueError('missing maximizer')
    ans=None if gain else sum(rows[-1][x] for x in roots)
    witness=None if gain else [q for x in roots for q in tree(x,len(types))]
    if witness is not None:
        pool=list(roots);total=0
        for x,k,u in witness:
            check(x in pool and any(c==k and list(w)==u for c,w in menu[x]),'witness')
            pool.remove(x);pool.extend(u);total+=k
        check(total==ans,'attainment')
    return dict(kinds=types,values=rows,unbounded=gain,ceiling=ans,witness=witness)

def read_table(out):
    base={k:[] for k in 'RPLHN'};expect={'base':[],'bridge':[]}
    for kind,a,*v in csv.reader((out/'rules.csv').read_text().splitlines()):
        if kind=='rule':base[a].append([int(v[0]),v[1]])
        else:
            check(len(expect[kind])==int(a),'order')
            expect[kind].append(dict(zip('RPLHN',map(int,v),strict=True)))
    bridge={**base,'N':base['N']+[[0,'L']]}
    check(solve(base,'R')['values']==expect['base'],'baseline recurrence')
    check(solve(bridge,'R')['values']==expect['bridge'],'bridge recurrence')
    return base,bridge

def inspect(out):
    base,bridge=read_table(out)
    variants={'base':base,'note_to_leaf':bridge,'refresh':{**base,'L':[[1,'L']]},
         'alias_cycle':{**base,'H':[[0,'RP']]},
         'one_root_per_update':{**base,'R':base['R']+[[0,'RR']]},
         'two_notes_only':{**base,'H':[[0,'RNN']]},
         'passive_trap':{**base,'Z':[[1,'Z']]}}
    ans={k:solve(m,'R') for k,m in variants.items()}
    ans['omission']=solve(base,'P')
    for k,z in ans.items():
        expected=4 if k in ('base','two_notes_only','passive_trap') else 2 if k=='omission' else None
        check(z['ceiling']==expected,(k,z))
    # If a particular supervisor permits both menus, take their actual union.
    left={'X':[(0,'YY')],'Y':[(1,'')]}
    right={'X':[(1,'')],'Y':[(0,'XX')]}
    together={k:left[k]+right[k] for k in 'XY'}
    for k,g,v in [('left',left,2),('right',right,1),('mixed',together,None)]:
        ans[k]=solve(g,'X');check(ans[k]['ceiling']==v,k)
    (out/'synthesis.json').write_text(json.dumps(ans,indent=2,sort_keys=True)+'\n')
    print('Derived from rule menus: activation',ans['base']['ceiling'],'omission',ans['omission']['ceiling'],
          'note conversion',ans['note_to_leaf']['unbounded'],'pooled',ans['mixed']['unbounded'])
    return ans

def brute():
    # One rule per kind, up to two children (multiset), cost zero or one.
    # Independent integer-price search. A finite 3-kind optimum has a
    # height-3 tree, hence at most 1+2+4=7 paid nodes. This bound is used
    # only by this checker, NOT by the synthesis procedure.
    K='ABC'
    options=[(c,''.join(l)) for c in (0,1) for m in range(3)
             for l in combinations_with_replacement(K,m)]
    histogram={};n=0
    for rules in product(options,repeat=3):
        menu=dict(zip(K,[[a] for a in rules]))
        got=solve(menu,'A')['ceiling']
        keys={'A'}
        for _ in K:keys.update(x for k in tuple(keys) for x in menu[k][0][1])
        ref=None
        for score in product(range(8),repeat=len(keys)):
            v=dict(zip(sorted(keys),score))
            if all(v[k]>=b+sum(v[x] for x in l) for k in keys for b,l in menu[k]):
                ref=v['A'];break
        check(got==ref,(rules,got,ref));n+=1
        label='unbounded' if ref is None else str(ref)
        histogram[label]=histogram.get(label,0)+1
    check(n==8000,n)
    return dict(total=n,counts=histogram,disagreements=0)

def finite_graphs():
    # Every 2-state graph with each directed edge absent, cost 0, or cost 1.
    # Compare positive-cycle criterion with direct potential enumeration.
    checked=bounded=0
    for cells in product((-1,0,1),repeat=4):
        E=[(k//2,k%2,w) for k,w in enumerate(cells) if w>=0]
        for start in (0,1):
            visible={start}|{y for x,y,_ in E if x==start}
            bad=any(x in visible and w and (x==y or any(i==y and j==x for i,j,_ in E)) for x,y,w in E)
            ok=any(all(v[x]>=w+v[y] for x,y,w in E if x in visible) for v in product(range(3),repeat=2))
            check(bad!=ok,'cycle test')
            checked+=1;bounded+=ok
    return dict(starts=checked,bounded=bounded,mismatches=0)

def test(out):
    a=inspect(out)
    z=dict(binary=brute(),interaction=finite_graphs())
    print('Exhaustive:',z)
    (out/'checks.json').write_text(json.dumps(z,indent=2,sort_keys=True)+'\n')
    return a
if __name__=='__main__':
    test(Path(sys.argv[1]))
