"""Small, exact, deterministic checks. No model, training data or network."""
from itertools import product,combinations
from math import prod
from fractions import Fraction

def flat(n,a):
    # Actual encoders for three paths that need distinct labels at time 2.
    # The helper uses m labels. A sender must use the same packet for
    # the same (private view, helper label). No code assumption in oracle.
    count=0
    for v in product(range(3),repeat=n):
        largest=max(len({a[i] for i in range(n) if v[i]==t}) for t in range(3))
        for m in (1,2,3):
            for k in (1,2):
                # All transcript prefixes can be used: unary then ternary.
                # Enumerate packets directly from one reference set of three:
                # no benefit from duplicate encodings of one answer.
                ok=False
                for hints in product(range(m),repeat=n):
                    for tags in product(range(3),repeat=n):
                        if all((tags[i]!=tags[j] or a[i]==a[j]) and
                               ((v[i],hints[i])!=(v[j],hints[j]) or tags[i]==tags[j])
                               for i,j in combinations(range(n),2)):
                            ok=True;break
                    if ok:break
                assert 4*k>=3 and ok==(largest<=m)
                count+=1
    return count

def run(x,y,a):
    t=u=0
    for v in a:
        t=max(v,t)+x;u=max(t,u)+y
    return u

def wires():
    count=0
    for h in range(11):
        fan=[];w=1
        for i in range(h):
            fan.append(3 if w*3<=2**(i+1) else 1);w*=fan[-1]
        for extra in product(range(3),repeat=h):
            if sum(extra)>5:continue
            ar=[2<<t for t in extra]
            back=1
            for f,r in reversed(list(zip(fan,ar))):
                back=(back*f+r-1)//r
            for k in {back,back-1}:
                paths=list(product(*(range(t) for t in fan)))
                sizes=[k]
                for f,r in zip(fan,ar):sizes.append(sizes[-1]*r//f)
                assert (sizes[-1]>0)==(k>=back)
                if k>=back and h<=6:
                    # Walk backward to produce actual packets; forward
                    # decoder does not know a slot for a future deadline.
                    for path in paths:
                        slot=0; letters=[]
                        for t in reversed(range(h)):
                            slot,y=divmod(path[t]*sizes[t+1]+slot,ar[t])
                            letters.append(y)
                        assert slot<k
                        for t,y in enumerate(reversed(letters)):
                            d,slot=divmod(slot*ar[t]+y,sizes[t+1])
                            assert d==path[t]
            mass=1+sum(Fraction(1,2**sum(extra[:i+1])) for i in range(h))
            assert back<=mass
            raw=1
            for f in reversed(fan):raw=(f*raw+1)//2
            assert raw<=back*(1<<sum(extra))
            if h and not any(extra[1:]):
                assert back==1+(raw-1)//(1<<sum(extra))
            count+=1
    return count

def probes():
    # All 3 binary experiments and all binary targets on 3 worlds.
    n=0; labels=list(product(range(2),repeat=3))
    for qs in product(labels,repeat=3):
        for a in labels:
            full=all(a[x]==a[y] or any(q[x]!=q[y] for q in qs)
                     for x,y in combinations(range(3),2))
            def search(cell,h):
                if len({a[x] for x in cell})<=1:return True
                if h==0:return False
                return any(all(search([x for x in cell if q[x]==j],h-1)
                               for j in (0,1)) for q in qs)
            assert search(range(3),3)==full
            n+=1
    return n

def main():
    checks=flat(4,[0,1,2,1]);print('Source/packet checks',checks)
    print('Forward/backward schedules',wires())
    print('Probe menus',probes())
    n=0
    for x,y in product(range(5),repeat=2):
        for a in product(range(4),repeat=5):
            assert run(x,y,a)==max(t+x+y+(4-i)*max(x,y) for i,t in enumerate(a))
            n+=1
    print('Tandem departure identities',n)
    print('Finite cross-checks passed; no inference service.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    main()
