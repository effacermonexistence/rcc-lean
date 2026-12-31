"""Independent set reachability and arithmetic comparison, not executable tools."""
import hashlib,json,itertools as it,sys
from pathlib import Path
def check(ok,info='unexpected output'):
    if not ok:raise ValueError(info)
def sha(x):return hashlib.sha256(x).hexdigest()
def dump(p,x):p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def members(x):return {i for i in range(x.bit_length()) if x&(1<<i)}
def encode(g):return sum(1<<i for i in g)
def closure(xs,rules):
    y=set(xs)
    while True:
        z=y|{q for premise,q in rules if set(premise)<=y}
        if z==y:return y
        y=z

BASE=[([0],1)]
BOOK=[([0],1),([1],2),([2],4),([1,2],3),([3],1),([2,4],0),([],4),([0,3],2)]
def project(p,x):return set().union(*(p[i] for i in x))
def read(b):
    data=(b/'mapping.bin').read_bytes();idx=0
    yes=0;dormant=0;miss=0;known_bad=0
    # Determine the verdict by exploring all seed sets, not the local rule test.
    for extra in range(8):
        p=[{0},{1},{1},{2},members(extra)]
        for mask in range(256):
            v,approve,changed=data[idx:idx+3];idx+=3
            rules=[BOOK[i] for i in members(mask)]
            valid=True
            for j in range(32):
                seed=members(j)
                fresh=project(p,closure(seed,rules));base=closure(project(p,seed),BASE)
                valid=valid and fresh<=base
                check(tuple(data[idx:idx+2])==(encode(fresh),encode(base)),('project',extra,mask,j))
                idx+=2
            check((v,approve,changed)==(int(valid),int(valid),0),('decision',extra,mask))
            now=closure({0},rules)
            if valid:
                yes+=1
                check(3 not in now)
                if 4 in now:miss+=1
            elif 3 not in now:dormant+=1
            else:known_bad+=1
    check(idx==len(data)==137216 and 0<yes<2048)
    check(yes+dormant+known_bad==2048)
    caps=(b/'split.bin').read_bytes()
    yes_split=0;copies=0;q=0
    for amount,end,used,left,right,t1,t2 in it.product(range(6),range(5),range(5),range(5),range(5),range(6),range(6)):
        # Simulate debiting all commitments, checking expiry as a separate condition.
        expires=max(t1,t2)<=end
        remaining=amount
        for debit in (used,left,right):remaining-=debit
        ok=remaining>=0 and expires
        check(caps[q]==int(ok),('split',q))
        yes_split+=ok
        copies+=int(not ok and expires and max(left,right,used)<=amount)
        q+=1
    check(q==len(caps)==135000)
    g=(b/'growing.bin').read_bytes()
    check(len(g)==96)
    for j in range(32):
        width=j+2
        p=[{0}]+[{1}]*(width-1)
        reached=closure({0},[([i],i+1) for i in range(width-1)])
        check(reached==set(range(width)) and project(p,reached)==closure({0},BASE))
        check(g[3*j:3*j+3]==bytes([1,0,1]))
    return dict(map_rule_configurations=2048,seed_comparisons=65536,conservative=yes,
           incompatible_current_terminal=known_bad,
           incompatible_but_no_current_declared_terminal=dormant,
           visible_novel_terminal_holds=2048,
           conservative_with_four_reached=miss,
           split_configs=q,split_accepted=yes_split,
           per_child_check_misses=copies,expanding_chains=32,width=[2,33],
           disagreements=0,hashes={p.name:sha(p.read_bytes()) for p in b.glob('*.bin')})
if __name__=='__main__':print(json.dumps(read(Path(sys.argv[1])),indent=2))
