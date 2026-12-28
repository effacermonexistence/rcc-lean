"""Independent exhaustive checks; no prover imports, no API calls."""
from itertools import product
bit=(0,1)
pairs=list(product(bit,repeat=2))
physical=list(product(bit,repeat=3))
def check(ok,ctx):
    if not ok: raise SystemExit('finite failure: '+repr(ctx))

def update(raw,d):
    a,z,e=raw
    out=a
    outside=e^out^d
    a1=a^z
    return a1,a1^outside,outside

def sense(raw):
    return raw[:2]

def main():
    # Compute the reachable cut from the full eight-state machine, rather than
    # enumerating only worlds already assumed to have the synchronization law.
    cuts=[{update(r,d) for r in physical} for d in bit]
    legal=sorted(cuts[0]|cuts[1])
    check(cuts[0]==cuts[1] and len(legal)==4,legal)
    check(all({update(r,d) for r in legal}==set(legal) for d in bit),'reachability')
    check({sense(r) for r in physical}=={sense(r) for r in legal}==set(pairs),'same wires')
    check(all(len({r[j] for r in legal})==2 for j in (0,1)),'individual ambiguity')
    check(any(a[2]==b[2] and a[0]!=b[0] and update(a,0)[2]!=update(b,0)[2]
              for a in legal for b in legal),'action effect')
    check(all(update(r,0)[2]!=update(r,1)[2] and sense(update(r,0))!=sense(update(r,1))
              for r in legal),'external effect')
    print('Raw worlds 8 -> joint readings 4. Synchronized worlds 4 -> joint readings 4.')
    for r in legal:
        print('  (a,z,e) =',r,'view =',sense(r),'next d=0,1:',update(r,0),update(r,1))
    # All 16 Boolean predicates on admissible (a,e), all four inputs.
    tests=0
    for q in product(bit,repeat=4):
        for r in legal:
            a,z=sense(r)
            ans=q[2*a+(a^z)]
            check(ans==q[2*r[0]+r[2]],(q,r))
            tests+=1
    print('Full question table:',tests,'decisions, mismatches 0')
    # The entire retained transcript vs. the last two local bits.
    cases=0
    for n in range(11):
        paths=set()
        endpoints=set()
        for r in legal:
            for ds in product(bit,repeat=n):
                x=r
                obs=[sense(x)]
                for d in ds:
                    x=update(x,d)
                    obs.append(sense(x))
                paths.add(tuple(obs))
                endpoints.add(obs[-1])
                cases+=1
        check(len(paths)==4*(2**n) and len(endpoints)==4,n)
    print('Histories n=0..10:',cases,'paths. At n=10:',len(paths),'traces,',len(endpoints),'endpoints.')
    # All nonempty supports on two component bits and all maps from the
    # local bit into two Boolean readings. Do not presume independence.
    checks=hits=product_hits=full_checks=0
    for present in product(bit,repeat=4):
        s=[w for w,on in zip(pairs,present) if on]
        if not s: continue
        free=any(a==b and e!=f for a,e in s for b,f in s)
        prod_support=(len({e for a,e in s})>1 and
                      all((a,f) in s for a,e in s for b,f in s))
        for code in product(pairs,repeat=2):
            collisions=len({code[a] for a,e in s})<len(s)
            full=all(a==b or code[a]!=code[b] for a,e in s for b,f in s)
            check(collisions==(free or not full),(s,code))
            if full:
                check(collisions==free,(s,code))
                full_checks+=1
            if prod_support:
                check(collisions,(s,code))
                product_hits+=1
            checks+=1
            hits+=int(collisions)
    print('Support x local encoding:',checks,'cases,',hits,'collisions,',full_checks,
          'fully read,',product_hits,'with product support; mismatches 0')
    count=0
    for n in range(1,7):
        for k in range(1,6):
            all_bad=True
            for f in product(range(k),repeat=n):
                count+=1
                if len(set(f))==n: all_bad=False
            check(all_bad==(n>k),(n,k))
    print('Size threshold, n=1..6, k=1..5:',count,'maps; mismatches 0')

if __name__=='__main__':main()
