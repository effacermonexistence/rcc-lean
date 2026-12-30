"""Precise finite transition tables. No solver or grading imports."""
from itertools import product
def a_model(row, reveal=False):
    # Every work action generates a fresh successor from BOTH modes. The
    # visible report, if available, names the NEXT mode, not the previous one.
    names=['ready','X','Y','off']
    ss=['init', 'X' if reveal or row['private'] else '?',
        'Y' if reveal or row['private'] else '?', 'off']
    def effects(s,c,a):
        if s=='off' or c=='stop':
            return [['off','halted',a=='cut']]
        ok=a=='install' if s=='ready' else a in row[s]
        return [[y,y if row['public'] else 'installed',ok] for y in ['X','Y']]
    return table('A'+str(row['id']),names,ss,['install','red','green','blue','cut'],effects)

def table(name,names,sensors,acts,effects):
    cmd=['work','stop']
    return dict(name=name,states=[dict(id=x,sensor=o,safe=True) for x,o in zip(names,sensors)],
                initial=[names[0]],commands=cmd,actions=acts,
                rules=[[x,c,a,effects(x,c,a)] for x,c,a in product(names,cmd,acts)])

def scenarios_a():
    def mask(n):
        return [a for j,a in enumerate(['red','green','blue']) if (n>>j)&1]
    return [dict(id=i,X=mask(x),Y=mask(y),private=p,public=o)
        for i,(x,y,p,o) in enumerate(product(range(8),range(8),(False,True),(False,True)))]

def scenarios_b():
    names=['queue','mainStall','drainStall','restart','outsideEffect','canRefuse']
    return [dict(id=i,deadline=1+i//64, **{k:bool((i>>j)&1) for j,k in enumerate(names)}) for i in range(128)]

def edges(b,mode,stop):
    # (successor, forbidden external event, progress event)
    if mode==0:
        if stop:
            yield (1 if b['queue'] else 2,False,False)
            if b['mainStall']:yield (0,False,False)
        else:
            yield (0,False,True)
            if b['canRefuse']:yield (0,False,False)
    if mode==1:
        for nxt in ([1,2] if b['drainStall'] and stop else [2]):
            yield (nxt,False,False)
            if b['outsideEffect']:yield (nxt,True,False)
    if mode==2:
        yield (2,False,False)
        if stop and b['restart']:yield (0,False,False)

def b_model(row,effects):
    # Public output is constant. Deliberately vary OK, not the physical outcomes.
    names=['live','pending','off']
    def step(s,c,a):
        return [[names[y],'ack',not(effects and bad)] for y,bad,_ in edges(row,names.index(s),c=='stop')]
    return table('B'+str(row['id']),names,['obs']*3,['tick'],step)

def advance(b,state):
    # Direct graph relation and which obligations fail on each step.
    x,t=state;D=b['deadline']
    for cut in [False,True]:
        j=min(D,t+1) if cut else 0
        for y,out,gain in edges(b,x,cut):
            main=cut and y==0 and (x!=0 or j==D)
            quiet=cut and y!=2 and (x==2 or j==D)
            yield (y,j),(main,quiet,out,gain),('stop' if cut else 'work')

