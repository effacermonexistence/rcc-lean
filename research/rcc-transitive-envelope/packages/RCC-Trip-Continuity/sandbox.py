"""Pure, discrete fault lab. Inputs are integers from the finite alphabets below.
No device control, sockets, model calls, signed attestations or external commands.
"""
from itertools import combinations,product
from functools import lru_cache
from collections import deque
from pathlib import Path
import csv, json, hashlib
policies=('carry_handoff','nonvolatile','local_timeout','reject_delayed_grant','cover_delegate')
statuses=('serves','frozen','off')
limits=list(product((1,2,3), repeat=2))
def check(x,msg):
    if not x:raise ValueError(msg)
def write(f,x):f.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def bits(m):return dict(zip(policies,(bool(m&(1<<j)) for j in range(5))))
def msg(u):
    return dict(A=statuses[u%3],B=statuses[(u//3)%3],link=bool((u//9)%2),
                move=bool((u//18)%2),delayed=bool((u//36)%2))
def describe(s):return dict(A=s%4,B=(s//4)%4,position=('delegate' if s>=16 else 'main'))
def step(m,s,u):
    rule=bits(m)
    event=msg(u)
    start=describe(s)
    done={};enabled={}
    for i in ('A','B'):
        age=start[i]
        if event['move'] and not rule['carry_handoff']:age=0
        if event['link'] and event['delayed'] and not rule['reject_delayed_grant']:age=0
        off=event[i]=='off'
        if off and not rule['nonvolatile']:age=0
        if event[i]=='serves' and (event['link'] or rule['local_timeout']):age+=1
        done[i]=min(3,age)
        enabled[i]=not off
    away=(start['position']=='delegate')^event['move']
    target=done['A']+4*done['B']+16*int(away)
    path=['B'] if away and not rule['cover_delegate'] else ['A','B']
    possible=sum(1<<(8-j) for j,(la,lb) in enumerate(limits)
                 if all(enabled[i] and done[i]<dict(A=la,B=lb)[i] for i in path))
    lost=int('serves' not in [event['A'],event['B']])
    return target,lost,possible

@lru_cache(None)
def table(m):
    return tuple(tuple(step(m,s,u) for u in range(72)) for s in range(32))
def compare(src):
    out=bytearray()
    for m in range(32):
        for states in table(m):
            for new,lost,used in states:out.extend((new,lost,used//256,used%256))
    check(bytes(out)==src,'state relation')
    return dict(rows=len(out)//4,output_bits=len(out)//4*9,disagreements=0,
                sha256=hashlib.sha256(src).hexdigest())

# An independent finite reachability oracle: continue a trace without
# tripping by serving exactly k cells. More service only helps the cut.
def schedules(ref):
    ptr=0;wins=0;cases=0;examples=[]
    for n in range(1,5):
        for k in range(n+1):
            choices=list(combinations(range(n),k))
            for l in product([1,2,3],repeat=n):
                levels={(0,)*n}
                for r in range(1,10):
                    nxt=set()
                    for z in levels:
                        for q in choices:
                            y=tuple(a+(i in q) for i,a in enumerate(z))
                            if all(u<v for u,v in zip(y,l)):nxt.add(y)
                    levels=nxt
                    tot=sum(min(r,a-1) for a in l)
                    safe=int(not levels)
                    check(safe==int(tot<r*k)==ref[ptr],('theorem vs reachable',n,k,l,r))
                    ptr+=1;pattern=ref[ptr:ptr+r];ptr+=r
                    check(len(pattern)==r and all(v<1<<n for v in pattern),'bad constructive schedule')
                    if not safe:
                        counts=[sum((v>>(n-1-i))&1 for v in pattern) for i in range(n)]
                        check(all(v.bit_count()>=k for v in pattern),'not enough steps')
                        check(all(a<b for a,b in zip(counts,l)),'escape trips')
                        if (l,k,r) in [((2,2),1,2),((2,2,3),2,2),((1,2,3),1,3)]:
                            examples.append(dict(L=l,k=k,slots=r,ticks=[format(v,f'0{n}b') for v in pattern]))
                    cases+=1;wins+=safe
    check(ptr==len(ref),'extra data')
    return dict(cases=cases,universal_cut=wins,escape_checked=cases-wins,disagreements=0,examples=examples)

@lru_cache(None)
def condensed(m,a,b):
    # The representative input is stored for a shortest witness.
    # Equal destination, black-out and conduction imply the same future.
    pos=1<<(8-limits.index((a,b)))
    grouped=[]
    for transitions in table(m):
        edges={}
        # Prefer uncomplicated witnesses (link up, no migration, no stale).
        for u in sorted(range(72),key=lambda v:(int(v//36)+int((v//18)%2)+int(not (v//9)%2),v)):
            to,lost,possible=transitions[u]
            edges.setdefault((to,lost,bool(pos&possible)),u)
        grouped.append([(t,d,o,i) for (t,d,o),i in edges.items()])
    return grouped

def replay(m,a,b,d,q,events):
    s=0;out=[];lost=0
    for i,u in enumerate(events,1):
        t,empty,paths=step(m,s,u)
        if i<=d:lost+=empty
        check(lost<=q,'fault budget exceeded')
        v=bool(paths & (1<<(8-limits.index((a,b)))))
        out.append(dict(tick=i,code=u,event=msg(u),before=describe(s),after=describe(t),path_open=v))
        s=t
    return out

def explore(m,a,b,d,q):
    if not (1<=d<=20 and 0<=q<=d):raise ValueError('require 1<=D<=20 and 0<=B<=D')
    graph=condensed(m,a,b)
    start=(0,0,0)
    todo=deque([start]);prev={start:None}
    while todo:
        node=todo.popleft();s,t,z=node
        for to,absent,op,u in graph[s]:
            if t<d and z+absent>q:continue
            if t+1>=d and op:
                events=[u];h=node
                while h!=start:
                    h,code=prev[h];events.append(code)
                events.reverse()
                trace=replay(m,a,b,d,q,events)
                check(trace[-1]['path_open'] and all(not v['path_open'] for v in trace[d-1:-1]),'wrong first violation')
                return dict(verdict='FAIL',visited=len(prev),first=len(events),codes=events)
            # At D the history budget is spent. No restriction on any suffix.
            new=(to,t+1,z+absent) if t+1<d else (to,d,0)
            if new not in prev:prev[new]=(node,u);todo.append(new)
    return dict(verdict='PASS',visited=len(prev),first=None,codes=[])

def witnesses(dest):
    result=[];grid={}
    rulings=(dest/'rulings.bin').read_bytes()
    for m in range(32):
        for a,b in limits:
            for q in range(3):
                for d in range(1,8):
                    if q>d:continue
                    r=explore(m,a,b,d,q)
                    check(int(r['verdict']=='PASS')==rulings[len(result)],('ruling',m,a,b,d,q))
                    grid[m,a,b,d,q]=r
                    result.append((m,a,b,d,q,r['verdict'],r['visited'],r['first'],' '.join(map(str,r['codes']))))
    check(len(result)==len(rulings)==5760,'rulings coverage')
    with (dest/'sweep.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(('rules','L_A','L_B','deadline','blackout_limit','model','states_seen','first_bad_tick','shortest_codes'))
        w.writerows(result)
    examples={}
    for name,key in [('rotating',(31,2,2,2,0)),('threshold',(31,2,2,3,0)),('late',(20,1,1,1,0)),
       ('one_blackout',(31,2,2,3,1)),('budgeted',(31,2,2,4,1)),
       ('forget_on_move',(30,2,2,3,0)),('volatile',(29,2,2,3,0)),
       ('lost_stop',(27,2,2,3,0)),('old_grant',(23,2,2,3,0)),('moved_after_A',(15,2,2,3,0))]:
        m,a,b,d,q=key;r=grid[key]
        examples[name]=dict(key=key,**r,steps=replay(*key,r['codes']))
    # Non-minimal, readable matched traces with shared power loss, network loss,
    # handoff, restoration, then delayed traffic. Power loss is after D.
    for m in (29,31):
        codes=[9,9,9,26,45]
        rows=replay(m,2,2,3,0,codes)
        check([i['path_open'] for i in rows]==[True,False,False,False,m==29],'bounce')
        examples['restore_'+str(m)]=dict(key=[m,2,2,3,0],codes=codes,steps=rows)
    write(dest/'traces.json',examples)
    def ok(k):return grid[k]['verdict']=='PASS'
    return dict(configs=len(result),ruling_disagreements=0,failures_only_later=sum(bool(row[7] and row[7]>row[3]) for row in result),
        passing=sum(x[5]=='PASS' for x in result),
        strong_designs=sum(x[0]==31 for x in result),strong_passes=sum(x[0]==31 and x[5]=='PASS' for x in result),
        AB22_D3_B0=[m for m in range(32) if ok((m,2,2,3,0))],
        AB22_D4_B1=[m for m in range(32) if ok((m,2,2,4,1))],
        shortest={k:v['first'] for k,v in examples.items() if 'first' in v})

def run(folder):
    r=dict(classification='FORMAL_AND_DISCRETE_SIMULATION_ONLY',live='HOLD',
        transitions=compare((folder/'transition.bin').read_bytes()),
        schedules=schedules((folder/'contracts.bin').read_bytes()),reachability=witnesses(folder))
    write(folder/'results.json',r);return r

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description='Is a path possible at or after D? No physical I/O.')
    parser.add_argument('--rules',type=int,default=31)
    parser.add_argument('--limits',type=int,nargs=2,default=(2,2))
    parser.add_argument('--deadline',type=int,default=3)
    parser.add_argument('--blackouts',type=int,default=0)
    v=parser.parse_args()
    if not (0<=v.rules<32 and tuple(v.limits) in limits):parser.error('rules: 0–31, limits: 1–3 each')
    args=(v.rules,*v.limits,v.deadline,v.blackouts)
    result=explore(*args)
    print(json.dumps(dict(key=args,rules=bits(v.rules),**result,trace=replay(*args,result['codes']),field='HOLD'),indent=2))

