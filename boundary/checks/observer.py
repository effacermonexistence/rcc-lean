"""Independent finite cross-checks. No Lean, remote calls, or downloaded data."""
from itertools import product, combinations
BITS = (0, 1)
MAPS = tuple(product(BITS,repeat=2))

def require(ok, case):
    if not ok:
        raise RuntimeError(repr(case))

def check_modes():
    # Allow all reference-free pairs of nonempty mode sets. Exhaust all
    # singleton and two-program subsets of the sixteen maps (mode,view) -> bit.
    paths = tuple(product(BITS,repeat=4))
    programs = tuple(combinations(paths,1)) + tuple(combinations(paths,2))
    tested = with_base = can_solve = 0
    missed = [0,0,0]
    no_reference_delta = 0
    for v,t,allowed in product(MAPS, MAPS, product(((0,), (1,), BITS), repeat=2)):
        trials = [(s,m) for s in BITS for m in allowed[s]]
        desired = {tuple(q[t[s]] for s,m in trials) for q in MAPS}
        consistent = {tuple(g[v[s]] for s in BITS) for g in MAPS
                      if t[0] != t[1] or g[v[0]] == g[v[1]]}
        sep = v[0] != v[1] or t[0] == t[1]
        # The common-mode-free test uses the actual legal machine inputs.
        lifted_sep = all((v[i],m)!=(v[j],k) or t[i]==t[j]
                         for i,m in trials for j,k in trials)
        eligible = {tuple(g[2*m+v[s]] for s,m in trials) for g in paths
                    if all(t[i]!=t[j] or g[2*m+v[i]]==g[2*k+v[j]]
                           for i,m in trials for j,k in trials)}
        for code in programs:
            out = {tuple(p[2*m+v[s]] for s,m in trials) for p in code}
            truth = desired <= out
            tested += 1
            can_solve += int(truth)
            require(truth == (lifted_sep and eligible <= out), ('lift',v,t,allowed,code))
            nominal = {tuple(p[v[s]] for s in BITS) for p in code}
            cap = consistent <= nominal
            stable = all(tuple(x[s] for s,m in trials) in out for x in nominal & consistent)
            pred = sep and cap and stable
            if all(0 in a for a in allowed):
                with_base += 1
                require(truth == pred, ('base',v,t,allowed,code))
                tests = [sep,cap,stable]
                if sum(tests)==2:
                    missed[tests.index(False)] += 1
            elif truth!=pred:
                no_reference_delta += 1
    require(min(missed)>0 and no_reference_delta>0,'ineffective controls')
    print('Mode sweep: %d lifted, %d with mode 0 always legal, %d robust; mismatches 0'
          % (tested,with_base,can_solve))
    print('Only one condition failed [information, computation, stability]:',missed)
    print('Expected disagreements applying the mode-0 test outside its domain:',no_reference_delta)

def all_gates(x,y,mask):
    # Partition truth-table rows by the two operands; unions enumerate all
    # 16 Boolean gates, including those that ignore either operand.
    vals = [0]
    for region in (x&y,x&~y,~x&y,~(x|y)&mask):
        vals += [z|region for z in vals]
    return vals

def check_formulas():
    total=0
    for n in range(4):
        rows = list(product(BITS,repeat=n+1))
        def column(f):
            return sum(f(s) << k for k,s in enumerate(rows))
        allones = (1 << len(rows))-1
        goal = column(lambda s:s[0])
        raw = column(lambda s:sum(s)%2)
        need = {0,allones,goal,allones^goal}
        stats=[]
        for mask in range(1<<n):
            coords = [raw]+[column(lambda s:s[i+1]) for i in range(n) if (mask>>i)&1]
            leaves = set([0,allones]+coords+[v^allones for v in coords])
            bycost=[leaves]
            for b in range(n+2):
                if b:
                    functions = set(bycost[-1])
                    for left in range((b-1)//2+1):
                        for x in bycost[left]:
                            for y in bycost[b-1-left]:
                                functions.update(all_gates(x,y,allones))
                    bycost.append(functions)
                for flip in BITS:
                    stable = {f for f in bycost[b] if not flip or (f^allones)==f}
                    solves=need <= stable
                    expect=mask==(1<<n)-1 and b>=n and not flip
                    require(solves==expect,(n,b,mask,flip,solves,expect))
                    total+=1
                if mask == (1<<n)-1:
                    stats.append(len(bycost[b]))
        print('n=%s, full mask: distinct computable tables at B=0..%s: %s' % (n,n+1,stats))
    print('Joint threshold sweep (n, mask, budget, flip): %d; mismatches 0' % total)

def check_compression():
    # Each 4-valued joint view is two pooled binary channels.
    # Test actual expressibility by tabulating all 16 Boolean decoders.
    states=range(4)
    labels=list(product(BITS,repeat=4))
    checked=four=reverse=core=0
    for view in product(states,repeat=4):
        represented={tuple(table[view[s]] for s in states) for table in labels}
        pairs=[(i,j) for i,j in combinations(states,2) if view[i]==view[j]]
        residual=bool(pairs)
        core+=int(residual)
        require(residual==(len(represented)<len(labels)),('capacity',view))
        # Decoding S is checked separately by enumerating all 4^4 decoders.
        decoder=any(all(d[view[i]]==i for i in states) for d in product(states,repeat=4))
        for inner,outer in product(labels,repeat=2):
            hi=any(inner[i]!=inner[j] for i,j in pairs)
            he=any(outer[i]!=outer[j] for i,j in pairs)
            per_facet=all(f not in represented for f in (inner,outer))
            for forced in (False,True):
                old=hi and he and not decoder and forced
                require(not old or residual,('four-to-one',view,inner,outer))
                require(old==(per_facet and forced),('packaging',view,inner,outer))
                checked+=1
                four+=int(old)
                reverse+=int(residual and forced and not old)
    require(four>0 and reverse>0 and 0<core<256,'degenerate compression check')
    print('Pooled view sweep: 256 maps; %d with a residual distinction; iff mismatches 0'%core)
    print('Four/one: %d combinations; %d Four; %d forced cases with residual but not Four; mismatches 0'
          %(checked,four,reverse))

if __name__=='__main__':
    check_compression()
    check_modes()
    check_formulas()
