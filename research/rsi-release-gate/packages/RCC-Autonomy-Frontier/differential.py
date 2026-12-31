"""Independent finite reference. Uses no imported model generator, scores or dependencies."""
import json,itertools as it,collections,functools as ft,math
stats=collections.Counter()
def check(key,x,y):
    assert x==y,(key,x,y)
    stats[key]+=1

def original():
    for length in range(1,11):
        for p in range(1<<length):
            # All binary attack histories, neutral evidence on the following step:
            # a single inversion witnesses disagreement regardless of the fact bit.
            m=(1<<length)-1
            lost=any((~p & a)!=0 for a in range(1<<length))
            check('periodic',not lost,p==m)
    for supports in it.product(range(1,8),repeat=3):
        for bits in range(8):
            allowed=forbid=0
            for w,S in enumerate(supports):
                if bits>>w&1:allowed|=S
                else:forbid|=S
            no_false=[g for g in range(8) if g&forbid==0]
            exact=[g for g in no_false if g&allowed==allowed]
            greatest=(allowed|forbid)&~forbid
            check('observations',(bool(exact),greatest in no_false,all((g&allowed)|greatest==greatest for g in no_false)),
                  (not (allowed & forbid),True,True))
    for a,b,c,d in it.product(range(5),repeat=4):
        for m in range(1,6):
            # same count-pair can share the same randomization
            values=[sum((b if s<i else a)+(d if s<j else c) for s in range(m))
                    for i in range(m+1) for j in range(m+1) if (a,b)!=(c,d) or i==j]
            check('buckets',min(values),m*(min(a,b)+min(c,d)))
    for m in range(1,21):
        check('worst_case_private_seed',min(max(m-k,k) for k in range(m+1)),(m+1)//2)

def label(w,q):return (q>>w)&1
def cost(tree,z,w):
    j=0;t=0
    for b in z:
        t+=int(b!=label(w,tree[j]))
        j=2*j+1+b
    return t
def words(n):return it.product(range(2),repeat=n)
def mirror(t,n):
    return tuple(t[(2**d-1)+j] for d in range(n) for j in reversed(range(2**d)))
def dual_test():
    worlds=range(3)
    # Nonempty allowed-plan masks, all 3-world tasks on two plans.
    # Critical subsets, including singleton obstruction if a plan set is empty.
    for n in (1,2):
        for t in it.product(range(8),repeat=(2**n-1)):
            rev=mirror(t,n)
            matrix={z:[cost(t,z,w) for w in worlds] for z in words(n)}
            dmat={z:[cost(rev,z,w) for w in worlds] for z in words(n)}
            for z,d in matrix.items():
                check('mirror', [a+b for a,b in zip(d,dmat[tuple(1-x for x in z)])],[n]*3)
            for ok in it.product(range(4),repeat=3):
                bad=[set(i for i in worlds if a>>i&1) for a in range(1,8)
                    if not any(all(not (a>>w&1) or ok[w]>>p&1 for w in worlds) for p in range(2))]
                for b in range(n):
                    success=all(any(all(v>b or (ok[w]>>p)&1 for w,v in enumerate(d))
                                    for p in range(2)) for d in matrix.values())
                    survival=all(any(d[w]<=n-1-b for w in U) for U in bad for d in dmat.values())
                    check('simultaneous_dual',success,survival)
    # Exercise a genuine three-way veto with no pairwise contradiction.
    ok=[3,5,6]
    check('triple', (all(a&b for a,b in it.combinations(ok,2)),bool(ok[0]&ok[1]&ok[2])),(True,False))

@ft.cache
def leaf(pool):
    # Two actual registers, orientation 0 or 1, three truthful sequential reads.
    # At index 1 both registers can flip together once, otherwise never.
    states=frozenset((z,x,x^z,int(i==1)) for i,z in pool for x in range(2))
    @ft.cache
    def solve(nodes,depth):
        if len({q[0] for q in nodes})<=1:return True
        if depth==3:return False
        pre=set(nodes)
        if depth:
            pre.update((z,a^1,b^1,0) for z,a,b,h in nodes if h==1)
        # A raw reading dominates its Boolean postprocessings.
        return any(all(solve(frozenset(q for q in pre if q[j]==v),depth+1)
                       for v in (0,1)) for j in (1,2))
    return solve(states,0)
@ft.cache
def actions(A,k):
    if not k:return leaf(A)
    return any(actions(frozenset((i//2 if i%2==a else 0,b) for i,b in A),k-1) for a in (0,1))

def adaptive(profiles,n,b,mode,menu):
    # Minimax search, not assuming the tree or the critical subset theorem.
    @ft.cache
    def game(items,d):
        if not items:return True
        if d==0:
            return actions(frozenset((w[0],w[1]) for w,f in items),mode)
        for q in menu:
            for answer in (0,1):
                child=tuple((w,f-int((w[2]>=q)!=answer)) for w,f in items if f or (w[2]>=q)==answer)
                if not game(child,d-1):break
            else:return True
        return False
    return game(tuple((w,b) for w in profiles),n)

def frontier():
    for k in range(3):
        m=2**(k+1)
        A=tuple((2**k+j//2,j%2,j) for j in range(m))
        for mask in range(1<<m):
            B=frozenset((w[0],w[1]) for i,w in enumerate(A) if mask>>i&1)
            check('physical_subsets',actions(B,k),len(B)<m)
        for n in range(1,k+3):
            # Full decision tree search over thresholds; at n=k+2 use the
            # forbidden-path tally to avoid enumerating all losing policies.
            if n<=3:check('adaptive_thresholds',adaptive(A,n,n-1,k,range(m+1)),n<=k+1)
            for thresholds in it.combinations_with_replacement(range(m+1),n):
                good=True
                for z in words(n):
                    B=frozenset((i,c) for i,c,j in A if any((j>=t)==v for t,v in zip(thresholds,z)))
                    if not actions(B,k):good=False;break
                check('fixed_thresholds',good,n==1 and len(set(j>=thresholds[0] for i,c,j in A))==2)
        for n in range(1,k+2):
            for z in words(n):
                B=[]
                for i,c,j in A:
                    L=0;R=m;flips=0
                    for ans in z:
                        mid=(L+R)//2
                        flips+=int((j>=mid)!=ans)
                        if ans:R=mid
                        else:L=mid
                    if flips<n:B.append((i,c))
                check('explicit_bisection',actions(frozenset(B),k),True)

def deployments():
    for n in range(1,6):
        allwords=range(1<<n)
        for z in allwords:
            candidates=[a for a in allwords if (a^z).bit_count()<n]
            remedies={a for a in allwords if all(a!=x for x in candidates)}
            check('veto_unique',remedies,{z^((1<<n)-1)})
            for x in candidates:
                for intended,reports,tag in it.product(range(2),range(8),range(2)):
                    if (reports^(7*intended)).bit_count()>1:continue
                    issued=tag^int(reports.bit_count()>=2)
                    check('authority_and_veto',((issued^tag)==intended,not x in remedies),(True,True))
        if n>=2:
            for x,y in it.combinations(allwords,2):
                check('pair_overlap',any((x^z).bit_count()<n and (y^z).bit_count()<n for z in allwords),True)
        for b in range(n+1):
            outputs=[{w for w in allwords if (x^w).bit_count()<=b} for x in allwords]
            check('exact_bit',any(not a&d for a,d in it.combinations(outputs,2)),n>2*b)

if __name__=='__main__':
    assert __debug__
    original(); dual_test();frontier();deployments()
    print(json.dumps(dict(checks=stats,original_recomputed=sum(stats[k] for k in ('periodic','observations','buckets')),
          comparisons=sum(stats.values()),mismatches=0),indent=1,sort_keys=True))
