# Exhaust every transition relation on two states, two actions, two outputs.
# State 0 initial. Output 1 prohibited. Require a successor in active mode.
from itertools import product
tot=0
wins=[0]*4
for bits in range(65536):
    # low pair of each nibble safe destinations, high pair forbidden
    edge=[[bits>>(4*(2*s+a))&15 for a in range(2)] for s in range(2)]
    for visible,active in product(range(2),repeat=2):
        def run(f):
            seen={0}
            todo=[0]
            while todo:
                s=todo.pop()
                b=edge[s][f[s if visible else 0]]
                if b>=4 or (active and not b):return False
                for t in range(2):
                    if b&(1<<t) and t not in seen:
                        seen.add(t);todo.append(t)
            return True
        brute=any(run(f) for f in product(range(2),repeat=1+visible))
        def cell(mask,v,a):
            for s in range(2):
                if mask&(1<<s) and s*visible==v:
                    b=edge[s][a]
                    if b & ~mask or (active and b==0):return False
            return True
        cert=any(all(any(cell(m,v,a) for a in range(2)) for v in range(1+visible)) for m in (1,3))
        assert brute==cert,(bits,visible,active)
        wins[2*visible+active]+=brute
        tot+=1
print(tot,'agreements. wins [blind safety,blind active,visible safety,visible active]',wins)
