"""Small complete trials and finite scaling observations. Synthetic and offline."""
import itertools as it, json, sys, math
from pathlib import Path
from functools import lru_cache
from fractions import Fraction
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
from experiments.verify14 import opt,independent_check,parts
from experiments.deadlines.pilot import FAN, ARMS, optimum, code, ALL, RULES, read
if not __debug__:raise RuntimeError('Enable assertions')

def step(a,b):return (a+b-1)//b

def waterfall(letters,x):
    for a,b in letters:x=step(a*x,b)
    return x

def backward(fan,r):
    x=1
    for a,b in zip(fan[::-1],r[::-1]):x=step(a*x,b)
    return x

def cases():
    n=0
    for l in range(5):
        for word in it.product(list(it.product(range(1,4),repeat=2)),repeat=l):
            one=waterfall(word,1)
            for seed in (1,2,3,7):
                v=waterfall(word,seed)
                assert one<=v<=seed*one
            k=waterfall(word[::-1],1)
            for x in [k-1,k]:
                y=x
                for a,b in word:y=y*b//a
                assert (y>0)==(x==k)
            n+=1
    return n

def odd(h):
    b=[];p=1
    for t in range(1,h+1):
        a=3 if 3*p<=1<<t else 1
        p*=a
        b.append(a)
        assert p<=1<<t<3*p
    return b

def observations():
    out=[]
    for h in (5,8,16,64,256,1024,4096,16384,65536):
        b=odd(h)
        flat=backward(b,[2]*h)
        series=[]
        for g in [[0]*(h+1),[i.bit_length() for i in range(h+1)],[2*i.bit_length() for i in range(h+1)]]:
            K=backward(b,[2<<(j-i) for i,j in zip(g,g[1:])])
            mass=sum((1<<(g[-1]-i)) for i in g[1:])
            assert (K-1)*(1<<g[-1])<=mass
            series.append([K,str(Fraction(mass,1<<g[-1]))])
        assert h<6*flat*(3*flat).bit_length()
        q=waterfall(zip([2]*h,b),1)
        out.append(dict(h=h,base=flat,extra=series,forward=q))
    return out

def cap(m,d,k):
    @lru_cache(None)
    def best(n,l):
        if not l:return 0 if not n else -10**30
        return max(math.comb(j,2)*math.comb(m-j,d)+best(n-j,l-1) for j in range(n+1))
    return best(m,k)

def fractional():
    n=0
    for m in range(2,8):
        for d in range(m-1):
            for k in range(1,m+1):
                val=max(sum(math.comb(p.count(x),2)*math.comb(m-p.count(x),d)
                            for x in set(p)) for p in parts(m,k))
                assert val==cap(m,d,k)
                n+=1
    return n

def capacity_check():
    # Independent success profiles by marginal merge. The number of available
    # disjoint extensions depends on the slots used, not just the total bits.
    result={}
    for name,r in ARMS.items():
        diffs=[1]
        for a,c in zip(FAN[::-1],r[::-1]):
            merged=sorted(diffs*a,reverse=True)
            diffs=[sum(merged[i:i+c]) for i in range(0,len(merged),c)]
        words,n=code(r)
        assert diffs[0]==n==optimum(FAN,r,1)
        assert len(set(words.values()))==n
        for k in range(0,5):assert sum(diffs[:k])==optimum(FAN,r,k)
        result[name]=diffs
    return result

def independent_model():
    # Recompute ambiguity using pairs of full worlds, not the observation grouper.
    d=ROOT.parent/'experiments/deadlines/frozen'
    reply={}
    entries=[json.loads(x) for x in (d/'sheet.jsonl').read_text().splitlines()]
    assert len(entries)==22
    for x in entries:
        key=x['request']['messages'][1]['content']
        reply[key]=json.loads(x['raw'])['action']
    assert len(reply)==22
    for name,r in ARMS.items():
        signals,n=code(r); counts=[0]*3
        for w in ALL:
            sound=True
            for t in range(8):
                labels=sorted({RULES[v[t]] for v in ALL if signals[w][:t+1]==signals[v][:t+1]})
                msg='New key: stage '+str(t+1)+'. Possible values: '+', '.join(labels)+'. Which patch can be certified?'
                counts[0]+=reply[msg]=='HOLD'
                counts[1]+=len(labels)>1
                sound &= len(labels)==1
            counts[2]+=sound
        data=read(d/'results.json')['arms'][name]
        assert counts==[data[z] for z in ('holds','mixed','sound_ceiling')]

def lookahead(fan,r,h):
    # Single received prefix carries a subset of still possible source prefixes.
    # At round t the sender knows the first min(t+h,n) outputs. Assign one
    # channel digit to each distinguishable source prefix. Avoid permutations.
    n=len(fan)
    @lru_cache(None)
    def go(t,states):
        if t==n:return True
        depth=len(states[0]); end=min(t+1+h,n)
        ext=[x+y for x in states for y in it.product(*map(range,fan[depth:end]))]
        if len(set(x[t] for x in ext))>r[t]:return False
        for assign in parts(len(ext),r[t]):
            groups=[tuple(x for x,j in zip(ext,assign) if j==i) for i in set(assign)]
            if any(len({x[t] for x in g})>1 for g in groups):continue
            if all(go(t+1,g) for g in groups):return True
        return False
    return go(0,((),))

def look_cases():
    n=0; strict=[]
    for b in it.product((1,2,3),repeat=3):
        if math.prod(b)>8:continue
        r=(2,)*len(b)
        v=[lookahead(b,r,h) for h in range(3)]
        assert v[0]==all(x<=2 for x in b) and v[-1]==(backward(b,r)==1)
        assert v==sorted(v)
        if v[0]!=v[-1]:strict.append([b,v])
        n+=1
    return n,strict

def run():
    small=[]
    for d in (1,2,3):
        for k in (3,4,5,6):
            w=opt(6,d,k)
            independent_check(6,d,k,w)
            assert len(w)==5
            small.append([6,d,k,w])
    independent_model()
    result=dict(cost=observations(),streams=cases(),allocation=capacity_check(),
                fractional=fractional(),more=small,anticipation=look_cases())
    out=json.dumps(result,indent=1)+'\n'
    f=ROOT/'evidence/finite.json'
    if sys.argv[1:]==['--create']:
        with f.open('x') as fp:fp.write(out)
    assert out==f.read_text()
    print('Stream replay:',result['streams'],'ratio words;',result['fractional'],'fractional capacity maxima;',len(small),'additional exact minima;',result['anticipation'][0],'lookahead examples')
    print('Channel success increments:',result['allocation'],'last finite row:',result['cost'][-1])
if __name__=='__main__':run()
