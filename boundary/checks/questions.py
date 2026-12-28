"""One public clock slice; finite cross-check, not the infinite-time proof."""
from itertools import combinations, product

states = list(product(range(3), range(4)))
pairs = list(combinations(range(3), 2))
settings = list(product(pairs,repeat=2))

def merge(pair,x):
    return pair[0] if x == pair[1] else x

# Outside is 0 for none and 1..3 for some 0..2.
def read(setting,w):
    x,y=w
    if y==0:
        return merge(setting[0],x),0
    if x==0:
        return 0,1+merge(setting[1],y-1)
    return w

def pair(f):
    return next((a,b) for a,b in pairs if f(a)==f(b))

def test():
    possible=[0]*len(settings)
    used=[0]*len(settings)
    exact=0
    for d in settings:
        img={w:read(d,w) for w in states}
        if len(set(img.values()))!=10:
            raise AssertionError('sensor not as specified')
        for j in (0,1):
            if not any(x[j]!=y[j] and x[1-j]==y[1-j] and img[x]==img[y]
                       for x,y in combinations(states,2)):
                raise AssertionError('missing hidden coordinate')
    for bits in product((False,True),repeat=len(states)):
        table=dict(zip(states,bits))
        # Select by hypothetical row values only, before the actual world is read.
        d=(pair(lambda x:table[x,0]),pair(lambda y:table[0,y+1]))
        used[settings.index(d)]+=1
        for k,setting in enumerate(settings):
            # Check whether ANY function of this single sensor can recover the label.
            labels={}
            for w in states:
                labels.setdefault(read(setting,w),set()).add(table[w])
            possible[k]+=int(all(len(cell)==1 for cell in labels.values()))
        for w in states:
            if table[read(d,w)]!=table[w]:
                raise AssertionError((d,w,bits))
            exact+=1
    if possible!=[1024]*9 or sum(used)!=4096 or exact!=49152:
        raise AssertionError((possible,used,exact))
    print('World count at one clock:',len(states))
    print('All Boolean truth tables at that clock:',sum(used))
    print('Tables exactly answerable with each fixed sensor:',possible)
    print('Tables assigned by the query-specific router:',used)
    print('Selected-sensor correct decisions:',exact,'/ 49152')

if __name__=='__main__':
    test()
