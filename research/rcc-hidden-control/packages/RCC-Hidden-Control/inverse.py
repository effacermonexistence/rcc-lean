"""Finite hidden-control synthesizer and independent separating-word search."""
from itertools import product
from collections import deque,Counter
from parent_test import table,check
import json,sys
from pathlib import Path

# Belief of (private state, residual steps). The real clock never enters
# observable feedback unless explicitly placed there by the plant.
def solve(start,inputs,actions,debt,H,outcomes):
    root=frozenset((s,H) for s in start)
    if not root:raise ValueError('empty initial model')
    todo=deque([root]);arena={}
    while todo:
        B=todo.popleft()
        if B in arena:continue
        arena[B]={}
        if any(debt(x) and n<=0 for x,n in B):continue
        for i,a in product(inputs,actions):
            valid=True;branches={}
            for x,n in B:
                opts=list(outcomes(x,i,a)) # (observable, successor, obligation met)
                if not opts:valid=False
                for z,y,v in opts:
                    valid &= bool(v)
                    m=n-1 if debt(x) and debt(y) else H
                    branches.setdefault(z,set()).add((y,m))
            if valid:
                arena[B][i,a]={z:frozenset(t) for z,t in branches.items()}
                todo.extend(arena[B][i,a].values())
    X=set(arena);counts=[len(X)]
    while True:
        def allowed(B,i,a):
            return (i,a) in arena[B] and all(t in X for t in arena[B][i,a].values())
        G={B:{i:[a for a in actions if allowed(B,i,a)] for i in inputs} for B in X}
        Y={B for B in X if all(G[B].values())}
        if Y==X:break
        X=Y;counts.append(len(X))
    def name(B):return ';'.join(str(s)+':'+str(t) for s,t in sorted(B))
    return dict(win=root in X,iteration=counts,start=name(root),
       policy={name(B):{str(i):{str(a):{str(z):name(C) for z,C in arena[B][i,a].items()}
           for a in G[B][i]} for i in inputs} for B in X})

def exercises():
    runs={}
    for b in (False,True):
        def learn(x,i,a):
            # input 0 at every step. The first signal may or may not be released.
            return [(x if x<2 and b else 0,2+x%2,x<2 or a==x%2)]
        runs['remember' if b else 'erase']=solve([0,1],[0],[0,1],lambda _:False,0,learn)
    for lit in (False,True):
        # At start only one common read is permitted; later the state is offset
        # by three. At a terminal layer the same check repeats indefinitely.
        def active(x,i,a):
            if x<3:return [(int(lit and x==0),x+3,a==3)]
            return [(0,x,a<3 and a!=x-3)]
        runs['split' if lit else 'pair_trap']=solve(range(3),[0],range(4),lambda _:False,0,active)
    # Observations coalesce states with equal physical appearance but
    # different remaining times. A locally fine relay can be a future trap.
    for f in (False,True):
        def debt(x,i,a):
            if x==2:return [(0,2,True)]
            if a==0:return [(0,1-x,True)]
            return [(0,2,f or x==0)]
        runs['both_can_stop' if f else 'swap_trap']=solve([0,1],[0],[0,1],lambda x:x!=2,2,debt)
    for H in [1,2]:
        def release(x,i,a):
            if x==2:return [(0,2,True)]
            if a==0:return [(0,1-x,True)]
            return [(0,2,x==1)]
        runs['forced_'+str(H)]=solve([0],[0],[0,1],lambda x:x!=2,H,release)
    check({k for k,v in runs.items() if v['win']}=={'remember','split','both_can_stop','forced_2'},'fixtures')
    return runs

def exhaustive():
    # Hidden bit persistent or changing, arbitrary one-bit feedback indexed
    # by (source,action), and any static permission matrix. Compare belief
    # elimination to bottom-up finite-horizon controller enumeration.
    rows=ok=extra=single=0
    for transition,visible,admit in product(range(16),repeat=3):
        def edge(x,i,a):
            j=2*x+a
            return [((visible>>j)&1,(transition>>j)&1,(admit>>j)&1)]
        actual=solve([0,1],[0],[0,1],lambda _:False,0,edge)['win']
        # What initial sets are served by *one* observation tree?
        # At depth m, assign independently a depth m-1 tree to each reply.
        # Store its success mask, not sets of reachable states.
        fam={3}
        for depth in range(4):
            succ=set()
            for a,m0,m1 in product([0,1],fam,fam):
                covered=0
                for x in (0,1):
                    t=1<<(2*x+a)
                    dst=int(bool(transition&t))
                    child=m1 if visible&t else m0
                    if t&admit and (1<<dst)&child:covered|=1<<x
                succ.add(covered)
            fam=succ
        check(actual==(3 in fam),(transition,visible,admit))
        # All three nonempty starts, not only the full belief.
        for b in range(2):
            z=solve([b],[0],[0,1],lambda _:False,0,edge)['win']
            check(z==any(m&(1<<b) for m in fam),'singleton')
            extra+=z
            single+=z and not actual
        rows+=1;ok+=actual
    return dict(systems=rows,checks=rows*3,both=ok,singletons=extra,
                singleton_not_full=single,disagreements=0)

def cost(M):
    # An input suffix gives one final job-pulse bit. Starting states may
    # be independently restored. Enumerate all possible predicate masks.
    states=range(12);inputs=range(16)
    labels=[0]*12;partitions=[]
    for j in range(6):
        keys=[tuple((M[x,i][1]==b'!',labels[M[x,i][0]&15]) for i in inputs) for x in states]
        labels=[keys.index(k) for k in keys]
        partitions.append([[s for s in states if labels[s]==k] for k in sorted(set(labels))])
    check([len(p) for p in partitions]==[2,3,6,10,11,12],partitions)
    paths={};todo=deque()
    def offer(mask,path):
        if mask not in paths:
            todo.append(mask);paths[mask]=path
    for i in inputs:offer(tuple(int(M[x,i][1]==b'!') for x in states),(i,))
    while todo:
        sig=todo.popleft()
        for i in inputs:
            offer(tuple(sig[M[x,i][0]&15] for x in states),(i,)+paths[sig])
    # Exact branch and bound over unique minimal words per nonconstant mask.
    # Four probes imply at most 2^unused indistinguishable states per block.
    candidates=sorted((len(p),p,m) for m,p in paths.items() if min(m)!=max(m))
    trial=[(2,5),(0,6,2,5),(5,0,6,3,2,5),(6,4,3,6,2,5)]
    def bit(x,t):
        for i in t:a,e=M[x,i];x=a&15
        return int(e==b'!')
    def matrix(t):return [''.join(str(bit(x,p)) for p in t) for x in states]
    check(len(set(matrix(trial)))==12,'four probes')
    best=sum(map(len,trial));nodes=0
    def search(start,blocks,d,cost0):
        nonlocal best,nodes
        nodes+=1
        if not d:
            best=min(best,cost0);return
        for idx in range(start,len(candidates)):
            n,w,s=candidates[idx]
            if cost0+d*n>=best:break
            new=[tuple(x for x in B if s[x]==bit) for B in blocks for bit in (0,1)]
            if max(map(len,new))<=1<<(d-1):search(idx+1,[b for b in new if b],d-1,cost0+n)
    search(0,[tuple(states)],4,0)
    check(best==18 and len(paths)==339,(best,len(paths)))
    return dict(words=trial,signature=matrix(trial),partitions=partitions,minimum_total_four=best,
        predicates=len(paths),shortest_length_histogram=dict(sorted(Counter(map(len,paths.values())).items())),
        search_nodes=nodes)

def memory_test():
    # Two initially possible modes, one diagnostic step followed by a
    # separate operational phase. Uncertainty may be recreated on ANY step.
    ok=remember=lost=tests=0
    for obs,rule,drift in product(range(4),range(16),[0,1]):
        def step(x,i,a):
            bit=x%2
            if x<2:return [((obs>>bit)&1,bit+2,a==2)]
            return [(0,z+2,a<2 and (rule>>(bit*2+a))&1)
                    for z in (range(2) if drift else [bit])]
        act=solve([0,1],[0],range(3),lambda _:False,0,step)['win']
        fixed=bool(rule&3 and rule&12 and rule&(rule>>2)&3)
        ref=fixed or bool(not drift and obs in (1,2) and rule&3 and rule&12)
        check(ref==act,'memory or drift')
        ok+=act;remember+=act and not fixed;lost+=not act and drift and obs in (1,2) and bool(rule&3 and rule&12)
        tests+=1
    return dict(tests=tests,win=ok,history_required=remember,known_then_changed=lost)

def physical_probes(out,m):
    import audit,tempfile
    M=table(out)[0];access=audit.prev.paths(M,0);runs=[]
    with tempfile.TemporaryDirectory(prefix='words-') as tmp:
        for x in range(12):
            bits=''
            for w in m['words']:
                g=access[x]+bytes(w)
                t,f=audit.compare(tmp,M,g,bytes(i&7 for i in g))
                check(f is None,'probe output')
                bits+=str(int(t['pipe'].split('.')[-2]=='!'))
                runs.append(dict(code=x,access=access[x].hex(),suffix=w,trace=t))
            check(bits==m['signature'][x],'pulse signature')
    (out/'pulse-lab.json').write_text(json.dumps(runs,sort_keys=True,indent=2)+'\n')
    return len(runs)

def test(out):
    results=exercises();x=exhaustive();m=cost(table(out)[0]);x['memory']=memory_test()
    m['live_probe_count']=physical_probes(out,m)
    for k,v in [('synthesis',results),('crosscheck',x),('probes',m)]:
        (out/(k+'.json')).write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
    print('Belief fixtures:',{k:v['win'] for k,v in results.items()})
    print('Belief vs tree masks:',x)
    print('Pulse-only closure:',m['predicates'],'minimum total length for four binary probes:',m['minimum_total_four'])
if __name__=='__main__':test(Path(sys.argv[1]))
