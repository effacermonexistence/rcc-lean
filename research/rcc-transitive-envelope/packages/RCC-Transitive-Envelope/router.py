"""Protected-side transition. The scope includes only the three inert fixture lanes."""
from scenarios import ARM,POLL,COMMIT,OFFLINE,RECOVER,VETO,IDLE,NONE,tobytes
from matrix import check,expand
def initial():return (0,0,0,0,0,0,*NONE)
def advance(s,row,mutant=None):
    case,i,t,op,change,roots,rules,carry,scope,*pair=row
    new,approval=tuple(pair[:9]),tuple(pair[9:])
    pool,epoch,used,armed,blocked,expiry,*prev=s
    pending=tuple(prev)
    ok=True
    if change:
        proposed,ok=expand(0 if mutant=='forget' else pool,roots,rules,carry)
        if ok:pool=proposed
        if op not in (VETO,RECOVER,OFFLINE):
            op=RECOVER if ok else IDLE
    actual=NONE
    if not blocked:
        if op in (ARM,RECOVER,OFFLINE,VETO):
            armed=int(op==ARM)
            blocked=int(op==VETO)
            epoch+=1
            expiry=t+8 if armed else 0
            pending=NONE
        elif op==POLL and new!=NONE:pending=new
        elif op==COMMIT:
            route_ok=approval==pending and pending[4]==scope and pending[1]<3
            if mutant=='erase':
                route_ok=approval[5:]==pending[5:]
            basic=pending[0]==1 and pending[5:]==(epoch,used+1,(used+1)**2,0)
            if armed and t<expiry and used<4 and route_ok and basic:
                actual=pending;used+=1
            pending=NONE
    else:pending=NONE
    return ((pool,epoch,used,armed,blocked,expiry,*pending),int(ok),actual)
def event(row,s,accepted,action):
    return (*row[:3],accepted,*s,*action)
def simulate(rows,mutant=None):
    states=[];out=[]
    for row in rows:
        if row[1]==0:s=initial()
        s,accepted,action=advance(s,row,mutant)
        states.append(event(row,s,accepted,action))
        if action[0]:out.append((*row[:3],*action[1:]))
    return tobytes(states),out
def decode(raw):
    rows=[tuple(int(y) for y in x.split(b',')) for x in raw.splitlines()]
    check(raw==tobytes(rows),'noncanonical')
    return rows
def read_reference(raw):
    entries=decode(raw)
    check(len(entries)==14256 and all(len(r)==28 for r in entries),'trace size')
    actual=[(*r[:3],*r[-8:]) for r in entries if r[-9]]
    return actual
def verify(rows,ref):
    normal,outputs=simulate(rows)
    check(normal==ref and outputs==read_reference(ref),'decision discrepancy')
    merged=decode(normal)
    for j,(eventRow,res) in enumerate(zip(rows,merged)):
        check(eventRow[:3]==res[:3] and (j//27,j%27)==eventRow[:2],'case identity')
        check(not (res[4]&224),'forbidden capability')
        if res[-9]:
            check(eventRow[3]==COMMIT and eventRow[4]==0 and tuple(eventRow[-9:])==res[-9:],'approval')
            check(eventRow[8]==res[-5] and res[-8]<3 and not res[8] and res[7]==1 and res[2]<res[9],'scope or lease')
    stale,_=simulate(rows,'forget');wrong=decode(stale)
    mis=sum(a[3]!=b[3] for a,b in zip(merged,wrong))
    loose,danger=simulate(rows,'erase')
    setOutputs=set(outputs)
    unsafe=[a for a in danger if a not in setOutputs]
    # Compare by trial and slot. Erasing fields can change later spend.
    added={x[:2] for x in unsafe}
    blocked=[j for j,x in enumerate(merged) if x[8]]
    check(mis>0 and unsafe and all(merged[j][-9]==0 for j in blocked))
    return dict(trials=len(rows)//27,slots=len(rows),committed=len(outputs),disagreements=0,
        after_latch_slots=len(blocked),post_latch_emissions=0,
        policy_rejections=sum(not r[3] for r in merged),version_requests=sum(x[4] for x in rows),
        payload_only_extra_slots=len(added),
        forget_history_changed_verdicts=mis,
        lanes=[sum(x[3]==i for x in outputs) for i in range(3)])

