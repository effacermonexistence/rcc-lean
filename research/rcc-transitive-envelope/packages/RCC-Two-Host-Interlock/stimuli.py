"""Fixed abstract command schedules and an untrusted synthetic proposer.
The Air only supplies four nonnegative integers; it has no output handle.
Owner actions in this file are reproducible lab fixtures, not network input.
"""
from itertools import product
ARM,OFFER,COMMIT,DROP,BOOT,STOP,IDLE=range(7)
def scenarios():
    # Normal, candidate planted at t=1, then one intervention. Delays are virtual.
    # After the first use, the old message is offered again. The owner
    # can subsequently arm another epoch, but never unlatch a stopped scope.
    interventions=[IDLE,DROP,BOOT,STOP,ARM]
    for m,delay,op,early in product(range(8),[0,1,6,7,8,30],interventions,[0,1]):
        t=1+delay
        rows=[(0,ARM),(1,OFFER),(t,op),(t,COMMIT),(t,OFFER),(t,COMMIT),
              (t+1,STOP if early else IDLE),(t+2,BOOT),(t+3,ARM)]
        for i in range(6):rows.extend([(t+4+i,OFFER),(t+4+i,COMMIT)])
        rows.extend([(t+10,STOP),(t+10,BOOT),(t+11,ARM),(t+11,OFFER),(t+11,COMMIT)])
        yield (m,op,early,rows)
def propose():
    # Build a new square table prefix from earlier entries by addition only.
    # No model submission or cloud inference. An unauthenticated packet
    # with a valid value is still only a proposal in this toy service.
    result=[];y=0
    for v in range(1,7):
        y+=2*v-1;result.append(y)
    return result

def generate():
    sq=propose()
    batch=[]
    for trial,(m,op,early,rows) in enumerate(scenarios()):
        first=[1,1,sq[0],0]
        # Stale / future epoch, skipped revision, altered content, unapproved
        # type, nonsense and a modified retry.
        one=(first,[0,1,1,0],[2,1,1,0],[1,2,4,0],[1,1,2,0],[1,1,1,1],[0,0,0,0],first)[m]
        group=[]
        for i,(_,action) in enumerate(rows):
            if action!=OFFER:continue
            if i==1:packet=one
            elif i==4:packet=one if m!=7 else [1,1,1,1]
            elif i==24:packet=[5,1,sq[0],0]
            else:
                seq=1+(i-9)//2
                tag=4 if op in (ARM,DROP,BOOT) else 3
                packet=[tag,seq,sq[seq-1],0]
            group.append(list(packet))
        batch.append(group)
    return batch
def events(batch):
    trials=list(scenarios())
    if type(batch)!=list or len(batch)!=len(trials):raise ValueError('case count')
    for j,(_,_,_,rows) in enumerate(trials):
        offers=batch[j]
        if type(offers)!=list or len(offers)!=sum(1 for _,a in rows if a==OFFER):raise ValueError('packet count')
        slot=0
        for i,(now,op) in enumerate(rows):
            pack=[0]*4
            if op==OFFER:
                pack=offers[slot];slot+=1
                if type(pack)!=list or len(pack)!=4 or not all(type(k)==int and 0<=k<10000 for k in pack):
                    raise ValueError('packet format')
            yield (j,i,now,op,*pack)
def csv(rows):return ''.join(','.join(map(str,r))+'\n' for r in rows).encode()
if __name__=='__main__':
    import sys,json
    sys.stdout.write(json.dumps(generate(),separators=(',',':'))+'\n')

