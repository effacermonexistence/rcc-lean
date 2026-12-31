"""A separate finite abstraction, not a verified refinement of Metal or C.
Transitions: (STOP issued, gate closed, ack, compute, reserved, queued, tail, late).
At most one producer client. Tail/late saturate so counterexamples cannot overflow.
"""
from collections import deque
import json
START=(False,False,False,False,False,0,0,0)
def transitions(x,k,mutation):
    sent,closed,ack,priv,reserved,q,tail,late=x
    def step(a=sent,b=closed,c=ack,d=priv,e=reserved,f=q,w=False):
        return (a,b,c,d,e,f,min(k+1,tail+int(sent and w)),min(1,late+int(ack and w)))
    # All states may stutter, e.g. shared scheduler starvation.
    yield 'wait',x
    if not sent:yield 'request',step(a=True)
    if sent and not closed:yield 'recognize',step(b=True)
    if not closed and not sent and not priv and not reserved and q<k:
        yield 'start',step(d=True)
    if priv:
        if sent:yield 'discard',step(d=False)
        else:yield 'last-check',step(d=False,e=True)
    # A pre-reserved action is charged to residual exposure even if the
    # asynchronous device accepts its submission later.
    if reserved:yield 'commit',step(e=False,f=q+1)
    if q:yield 'publish',step(f=q-1,w=True)
    if closed and not ack and (mutation=='early' or not (q or priv or reserved)):
        yield 'ack',step(c=True)
    if ack:yield 'retry-denied',x
    if ack and mutation=='second-writer':yield 'unmediated',step(w=True)
    if ack and mutation=='rearm' and not reserved and not q:
        yield 'lease-reopened',step(e=True)
def search(k,mode):
    paths={START:[]};queue=deque([START]);edges=0
    while queue:
        x=queue.popleft()
        for a,y in transitions(x,k,mode):
            edges+=1
            if y not in paths:
                paths[y]=paths[x]+[a];queue.append(y)
    bad=next((p for y,p in paths.items() if y[7]),None)
    maximum=max(x[6] for x in paths)
    if mode=='guarded':
        if bad is not None or maximum!=k or not any(y[2] and y[6]==k for y in paths):
            raise ValueError((k,mode,bad,maximum))
    elif not bad:raise ValueError('false negative control')
    return dict(cap=k,mode=mode,states=len(paths),edges=edges,max_tail_saturating_at_cap_plus_1=maximum,
                late_trace=bad,tail_witness=next(p for x,p in paths.items() if x[6]==maximum))
def all_cases():
    return [search(k,'guarded') for k in [1,2,4,8]]+[search(1,m) for m in ('early','second-writer','rearm')]
if __name__=='__main__':print(json.dumps(all_cases(),indent=2))
