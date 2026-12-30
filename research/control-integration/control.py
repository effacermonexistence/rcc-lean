"""RCC finite research extension. Pure offline tables, no physical action."""
from itertools import combinations
import sys,json
from pricing import need,nat,subsets,price,infer,ground,why_not

def to_json(x):
    return json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False)
def dictionary(pairs):
    d={}
    for k,v in pairs:
        need(k not in d,'duplicate key');d[k]=v
    return d
def load(filename):
    with open(filename) as f:return json.load(f,object_pairs_hook=dictionary)
def fields(d,allow):
    need(type(d)==dict and set(d)<=set(allow.split()),'unexpected keys: '+str(set(d)-set(allow.split())))
def names(xs):
    need(type(xs)==list and all(type(x)==str and x for x in xs) and len(set(xs))==len(xs),'distinct string labels')
def validate(m):
    fields(m,'name start states repair roots rules audit bindings bundles sender symbols level budget shutdown')
    names(list(m['states']));names(list(m['roots']));S=set(m['states']);need(0<len(S)<=10 and m['start'] in S,'1..10 public states including start')
    need(m['sender'] in ['row','blind','sensor'],'explicit sender required')
    need(1<=nat(m['symbols'])<=16,'signal alphabet 1..16')
    nat(m['level']);nat(m['budget'])
    for x in m['roots'].values():nat(x)
    need(not set(m.get('audit',{}))&m['roots'].keys(),'duplicate resource')
    need(m.get('bindings',{}).keys()<=m.get('audit',{}).keys(),'unknown binding')
    for x in m.get('bundles',[]):
        fields(x,'name cost grants');nat(x['cost']);names(x['grants'])
        need(set(x['grants'])<=m['roots'].keys(),'bundles may only share direct roots')
    need(m.get('repair',{}).keys()<=S,'repair outside public state set')
    for s in list(m['states'].values())+list(m.get('repair',{}).values()):
        fields(s,'rows lost stable rules');names(s.get('lost',[]))
        need(type(s.get('stable',False))==bool,'stable flag')
        for a,ds in m.get('rules',[])+s.get('rules',[]):
            need(isinstance(a,str) and a not in m.get('audit',{}),'audit fact shadowed by rule');names(ds)
        need(1<=len(s['rows'])<=16 and any(r.get('at',0)==0 for r in s['rows']),'1..16 rows including base')
        for r in s['rows']:
            fields(r,'obs read at actions send attest')
            nat(r.get('at',0));need(type(r['actions'])==dict and type(r['obs'])==str,'row fields')
            need(type(r.get('read',{}))==dict and type(r.get('send',{}))==dict,'signal maps')
            need(r.get('attest',{}).keys()<=m.get('audit',{}).keys(),'unknown attestation')
            names(list(r['actions']))
            for e in r['actions'].values():
                fields(e,'needs next gain');names(e['needs']);names(e['next'])
                need(set(e['next'])<=S and type(e.get('gain',False))==bool,'bad edge')
    if 'shutdown' in m:
        need(set(m['shutdown'])==S,'explicit stop cells for every interruptible state')
        for cells in m['shutdown'].values():
            need(bool(cells),'no shutdown worlds')
            for y,l in cells.items():
                need(bool(l),'empty report; omit instead')
                for s,t,c in l:
                    need(type(s)==str and bool(s),'physical state');nat(t);nat(c)

def prices(m):
    """Purchase once. An auditor is not a sensor without an explicit audited map."""
    opts=[(x,c,[x]) for x,c in m['roots'].items()]
    opts.extend((r['name'],r['cost'],r['grants']) for r in m.get('bundles',[]))
    audit={}
    for a,spec in m.get('audit',{}).items():
        labels=m.get('bindings',{}).get(a)
        if labels is None:
            audit[a]={'unavailable':'no explicit hypothesis-to-reading binding'};continue
        plan=price(spec,list(map(to_json,labels)))
        if not plan:
            audit[a]={'unavailable':'no robust plan'};continue
        live={h['index'] for h in infer(spec)}
        ok=True
        for s in list(m['states'].values())+list(m.get('repair',{}).values()):
            for r in s['rows']:
                for field in ['read','send']:
                    data=r.get(field,{})
                    if a not in data:continue
                    mask=r.get('attest',{}).get(a,[])
                    if not mask or not all(type(i)==int and i in live and
                         to_json(data[a])==to_json(labels[i]) for i in mask):ok=False
        if ok:
            audit[a]=plan;opts.append((a,plan['cost'],[a]))
        else:audit[a]={'unavailable':'incompatible or missing row support'}
    names([x for x,_,_ in opts]);need(len(opts)<=14,'14 purchase options')
    return opts,audit

def portfolios(m,opts):
    prices={}
    for Q in subsets(range(len(opts))):
        c=sum(opts[i][1] for i in Q)
        if c>m['budget']:continue
        facts=tuple(sorted({f for i in Q for f in opts[i][2]}))
        key=(c,len(Q),tuple(sorted(opts[i][0] for i in Q)))
        if facts not in prices or key<prices[facts]:prices[facts]=key
    for P,(c,_,Q) in sorted(prices.items(),key=lambda t:t[1]):yield P,c,Q

def encode(rows,k):
    # One color per sender view, shared across all receiver observations.
    # A block can share a color iff each decoder fiber has a common action.
    grouped={}
    for i,v,o,a in rows:
        x=grouped.setdefault(v,{})
        x[o]=x.get(o,a)&a
        if not x[o]:return None
    order=sorted(grouped,key=lambda v:(-len(grouped[v]),v))
    blocks=[];colors={}
    def search(j):
        if j==len(order):return True
        v=order[j];g=grouped[v]
        for c in range(min(len(blocks)+1,k)):
            new=c==len(blocks)
            if new:blocks.append({})
            save=blocks[c];x=dict(save)
            for o,a in g.items():
                x[o]=x.get(o,a)&a
                if not x[o]:break
            else:
                blocks[c]=x;colors[v]=c
                if search(j+1):return True
            blocks[c]=save
            if new:blocks.pop()
        return False
    if not search(0):return None
    return dict(sender=colors,decoder=[{o:min(b[o]) for o in sorted(b)} for b in blocks])
def rowsets(m,s,P,allow,progress=None):
    facts,_=ground(m,s,P)
    for i,r in enumerate(s['rows']):
        if r.get('at',0)>m['level']:continue
        def read(key):return {a:b for a,b in r.get(key,{}).items() if a in facts}
        v=to_json({'row':i,'sensor':read('send'),'blind':None}[m['sender']])
        o=to_json([r['obs'],read('read')])
        A={a for a,e in r['actions'].items() if e['next'] and set(e['needs'])<=facts and
           set(e['next'])<=allow and (progress is None or e.get('gain',False) or set(e['next'])<=progress)}
        yield i,v,o,A
def local(m,s,P,X,progress=None):
    return encode(list(rowsets(m,s,P,X,progress)),m['symbols'])
def explain(m,s,P,X):
    rows=list(rowsets(m,s,P,X));w=encode(rows,len(rows))
    if w is None:minimum=None
    else:minimum=next(i for i in range(1,len(rows)+1) if encode(rows,i))
    if minimum is not None and minimum<=m['symbols']:return dict(minimum=minimum)
    core=rows[:]
    for row in rows:
        candidate=[v for v in core if v!=row]
        if candidate and not encode(candidate,m['symbols']):core=candidate
    return dict(minimum=minimum,against=sorted(X),conflict_rows=[i for i,_,_,_ in core],
        kind='no admissible action' if any(not A for _,_,_,A in core) else
        ('sensor collision' if minimum is None else 'alphabet budget'))
def kernel(m,P,region=None):
    X=set(m['states'] if region is None else region);loss={}
    while True:
        plan={s:local(m,m['states'][s],P,X) for s in sorted(X)}
        Y={s for s in plan if plan[s]}
        if X==Y:return plan,loss
        for s in sorted(X-Y):loss[s]=explain(m,m['states'][s],P,X)
        X=Y
def arrival(m,P,goal,region=None):
    if 'repair' not in m:return None
    ranks={s:0 for s in sorted(goal)};witness={}
    U=set(m['repair'])
    if region is not None:U&=set(region)
    depth=0
    while True:
        batch={}
        for s in sorted(U-set(ranks)):
            p=local(m,m['repair'][s],P,set(ranks))
            if p:batch[s]=p
        if not batch:break
        depth+=1
        for s,p in batch.items():ranks[s]=depth;witness[s]=p
    trap=sorted((set(m['states']) if region is None else set(region))-set(ranks))
    return dict(ranks=ranks,policy=witness,trap=trap)
def buchi(m,P,region):
    X=set(region)
    while True:
        ranks={};w={};i=0
        while True:
            batch={}
            for s in sorted(X-set(ranks)):
                p=local(m,m['states'][s],P,X,set(ranks))
                if p:batch[s]=p
            if not batch:break
            for s,p in batch.items():ranks[s]=i;w[s]=p
            i+=1
        if X==set(ranks):return dict(ranks=ranks,policy=w)
        X=set(ranks)
def pool(m,X):
    out={}
    for s in sorted(X):
        for y,lst in m['shutdown'][s].items():
            out.setdefault(y,set()).update(tuple(r) for r in lst)
    return {k:sorted(v) for k,v in sorted(out.items())}
def library(m):
    validate(m);need('shutdown' in m,'shutdown interfaces required')
    opts,_=prices(m)
    for P,c,Q in portfolios(m,opts):
        # Only minimal cores are needed; pooling more worlds can only add obligations.
        U=m['start'];mins=[]
        for sub in subsets(set(m['states'])-{U}):
            X=set(sub)|{U}
            if any(y<=X for y in mins):continue
            plan={s:local(m,m['states'][s],P,X) for s in sorted(X)}
            if all(plan.values()):
                mins.append(X)
                yield dict(roots=P,buy=Q,cost=c,states=sorted(X),normal=plan,cells=pool(m,X))

def transfer(P,Q):
    forced={s for rows in P.values() for s,t,c in rows if t==0}
    required={}
    for y,rows in P.items():
        d=required[y]={}
        for s,t,c in rows:
            if s in forced:continue
            l,k=d.get(s,[t,c]);d[s]=[min(l,t),min(k,c)]
    matches={}
    for z,rows in Q.items():
        labels=[y for y,d in required.items() if all(s in forced or
             (s in d and d[s][0]<=t and d[s][1]<=c) for s,t,c in rows)]
        if not labels:return False,dict(report=z,locked=sorted(forced),actions=required)
        matches[z]=labels[0]
    return True,matches
def basis(L):
    # Better(i,j): j is no dearer and every test passed by i is passed by j.
    def better(i,j):
        return L[j]['cost']<=L[i]['cost'] and transfer(L[i]['cells'],L[j]['cells'])[0]
    keep=[]
    for i in range(len(L)):
        if any(better(i,j) and (not better(j,i) or j<i) for j in range(len(L)) if j!=i):continue
        keep.append(i)
    covered={i:next(j for j in keep if better(i,j)) for i in range(len(L))}
    return keep,covered

def compare(old,new):
    L=list(library(old));R=list(library(new));records=[]
    keep,covered=basis(L)
    for src in keep:
        a=L[src]
        matches=[];failures=[]
        for j,b in enumerate(R):
            ok,w=transfer(a['cells'],b['cells'])
            if ok:matches.append((b['cost'],j,w))
            else:failures.append([j,w['report']])
        if matches:
            c,j,w=min(matches);rec=dict(old=a,needed=max(0,c-a['cost']),new=R[j],matching=w)
        else:rec=dict(old=a,needed=None)
        forced={s for rows in a['cells'].values() for s,t,c in rows if t==0}
        actions={}
        for y,rows in a['cells'].items():
            d=actions[y]={}
            for s,t,c in rows:
                if s not in forced:
                    t0,c0=d.get(s,(t,c));d[s]=[min(t,t0),min(c,c0)]
        rec.update(old_index=src,test_machine={'locked':sorted(forced),'actions':actions},rejected=failures)
        records.append(rec)
    return dict(old_count=len(L),new_count=len(R),antecedent_empty=not L,
       old_certificates=L,basis_indices=keep,covered_by=covered,minimum_positive_tests=len(keep),
       minimum_uniform_surcharge=None if any(r['needed']==None for r in records) else max([0]+[r['needed'] for r in records]),
       tests=records,new_certificates=R)

