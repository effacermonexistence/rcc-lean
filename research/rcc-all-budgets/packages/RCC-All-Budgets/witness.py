"""Construct a worst-case path for the lab's first-permitted policy. No hidden inputs to the reader."""
from functools import lru_cache
from cuts import test,query
from pathlib import Path
import json,sys
cols=[(0,1,2)+tuple((x+j)%3 for x in range(3)) for j in range(3) for _ in range(4)]

def example(b,h):
    ans=test(cols,6,3,b,h);q=ans["reads"]
    if q is None:return None
    r=ans["extra"]
    @lru_cache(None)
    def seek(l,u,H):
        A=[i for i in range(3) if l[i]<=b]
        B=[i for i in range(3,6) if l[i]<=b]
        if not (A or B):return None
        if not A or not B:return () if 12-len(u)==q else None
        t=12-len(u)-(h-H)
        j=next(j for j in u if not any(t==r+l[x]+l[y] and cols[j][x]==cols[j][y] for x in A for y in B))
        for a in ([None] if H else [])+[0,1,2,3]:
            new=tuple(k+int(a is not None and a!=c) for k,c in zip(l,cols[j]))
            p=seek(new,tuple(i for i in u if i!=j),H-int(a is None))
            if p is not None:return ((j,a),)+p
        return None
    trace=seek((0,)*6,tuple(range(12)),h)
    if not trace or len(trace)!=q:raise ValueError((b,h,q,trace))
    for j,(i,a) in enumerate(trace):
        if query(cols,6,3,b,h,trace[:j])['index']!=i:raise ValueError('off policy')
    if query(cols,6,3,b,h,trace)['state'] not in ('left','right'):raise ValueError('terminal')
    return trace

if __name__=='__main__':
    result={f'{b},{h}':p for b in range(9) for h in range(10) if (p:=example(b,h)) is not None}
    data=json.dumps(result,sort_keys=True,separators=(',',':'))
    if sys.argv[1:]==['--check']:
        text=Path(__file__).with_name('Lab.html').read_text()
        if 'const worst='+data+'\n' not in text:raise ValueError('lab mismatch')
        print('PASS worst transcripts:',len(result))
    else:print(data)
