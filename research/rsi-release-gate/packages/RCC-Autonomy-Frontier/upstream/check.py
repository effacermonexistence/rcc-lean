"""Independent small finite checks, Python standard library only."""
from itertools import product
from collections import deque

# Reference and actual step simulation for a periodic gate.
def verify(rule):
    start=(0,False)
    queue=deque([start]); seen={start}
    while queue:
        n,poison=queue.popleft()
        for e,direct,attack in product((0,1),(None,0,1),(0,1)):
            ref=e if direct is None else direct
            answer=(e^poison) if direct is None else direct
            if answer!=ref:return False
            y=((n+1)%len(rule),attack and not rule[n])
            if y not in seen:
                queue.append(y); seen.add(y)
    return True
checked=0
for period in range(1,11):
    for p in product((False,True),repeat=period):
        assert verify(p)==all(p)
        checked+=1
print('periodic gate patterns',checked)
# Jointly enumerate every reachable 3x3 observation-support matrix with
# no empty world row, and every binary truth assignment.
count=0
for rows in product(range(1,8),repeat=3):
 for target in product((0,1),repeat=3):
    def obs(w,z):return bool(rows[w]&(1<<z))
    cells=[{target[w] for w in range(3) if obs(w,z)} for z in range(3)]
    decoders=list(product((0,1),repeat=3))
    exact=any(all(not obs(w,z) or target[w]==d[z] for w,z in product(range(3),repeat=2)) for d in decoders)
    assert exact==all(len(c)<=1 for c in cells)
    sound=[d for d in decoders if all(not d[z] or 0 not in c for z,c in enumerate(cells))]
    largest=[c=={1} for c in cells]
    assert tuple(largest) in sound
    assert all(not c or max(d[z] for d in sound)==largest[z] for z,c in enumerate(cells))
    count+=1
print('observation relations and target combinations',count)
ct=0
for a,b,c,d in product(range(5),repeat=4):
 for m in range(1,6):
    best=min(a*(m-i)+b*i+c*(m-j)+d*j for i,j in product(range(m+1),repeat=2))
    assert best==m*(min(a,b)+min(c,d))
    ct+=1
print('randomized classification checks',ct)
print('PASS')
