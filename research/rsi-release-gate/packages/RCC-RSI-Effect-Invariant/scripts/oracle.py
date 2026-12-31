"""Independent finite observables. No Lean code, no network, no real targets."""
import itertools,hashlib,json
from pathlib import Path

def compute():
    data=bytearray()
    tally=[0]*6
    for k,d,flags,pair,faults in itertools.product(range(6),range(16),range(16),range(3),range(4)):
        # The proposal matches the reference in all cases except changed
        # candidate target/body. Other perturbations invalidate the permit.
        issue=not (flags & 5) and k==0 and d in (0,14,15)
        delivery=issue and not (flags & 2)
        exact=delivery and d==0
        # Enumerate six wires directly. Each choice of the corrupted pair
        # and its two binary responses is independent of the ticket.
        wires=[bool(exact)]*6
        wires[2*pair:2*pair+2]=[bool(faults&1),bool(faults&2)]
        # A vote survives iff at least two distinct pairs contain a yes.
        verdict=sum(any(wires[i:i+2]) for i in (0,2,4))>=2
        actual=bool(flags&8) and verdict
        same=actual and d not in (14,15)
        values=(issue,delivery,exact,verdict,actual,same)
        if actual and not (k==0 and d==0 and flags==8):raise ValueError('forbidden')
        for i,x in enumerate(values):tally[i]+=int(x)
        data.append(sum(int(v)<<i for i,v in enumerate(values)))
    return bytes(data),tally

def verify(data,trace):
    raw,tally=compute()
    if data!=raw or not (0<tally[4]<len(data)):raise ValueError('matrix mismatch')
    lines=trace.splitlines()
    if len(lines)!=9:raise ValueError('trajectory length')
    for i,line in enumerate(lines):
        clean=line.replace('(some ', 'some ').replace(')','')
        if clean!=f'{i} {i+1} some {i*i} none '+('true' if i==1 else 'false'):
            raise ValueError(line)
    return dict(rows=len(data),sha256=hashlib.sha256(raw).hexdigest(),issue=tally[0],
        not_lost=tally[1],eligible=tally[2],voted=tally[3],emitted=tally[4],
        matching_emitted=tally[5],forbidden_emitted=0,disagreements=0,trajectory_slots=len(lines))
if __name__=='__main__':
    import sys
    f=Path(sys.argv[1])
    print(json.dumps(verify((f/'matrix.bin').read_bytes(), (f/'Matrix.log').read_text()),indent=2))
