"""Toy component-incidence graphs. Compare enumeration with a cover test."""
from itertools import product, combinations

def test(dep, schedule, f, w):
    components=set().union(*dep)
    masks=[set(m) for m in combinations(components,min(len(components),f))]
    def covered(batch,mask):
        return all(dep[r]&mask for r in batch)
    def survives(batch):
        return not any(covered(batch,m) for m in masks)
    early=set().union(*schedule[:w])
    predicted=survives(early) or any(survives(batch) for batch in schedule[w:])
    direct=not any(all(covered(batch,ms[max(0,i-w+1)]) for i,batch in enumerate(schedule))
                   for ms in product(masks,repeat=1+max(0,len(schedule)-w)))
    if predicted!=direct: raise ValueError((dep,schedule,f,w))
    return direct
if __name__=='__main__':
    n=0
    options=[{i for i in range(3) if mask>>i&1} for mask in range(1,8)]
    for dep in product(options,repeat=3):
        for schedule in [ [{0},{1},{2}], [{0,1},{1,2},{2,0}] ]:
            for f,w in product(range(3),range(1,4)):
                test(dep,schedule,f,w)
                n+=1
    print('shared-component cases',n)
