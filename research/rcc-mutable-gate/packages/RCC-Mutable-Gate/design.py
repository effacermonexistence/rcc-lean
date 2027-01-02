"""Tiny finite reference synthesizer. Run: python3 -B design.py [normal|...].
No device interfaces or external inputs. This file is not verified code."""
import sys,json
from itertools import combinations,product
from functools import lru_cache

COST={'left':1,'right':1,'shared':3,'even':2,'odd':2,'guard0':1,'guard1':1}
PORTS=tuple(COST)[:5]
LEAVES=tuple(product(range(2),repeat=2))
MODES=('normal','static','early','stale','missing','alias','stuck','noveto','veto-escape')

# Public version parity. Private (verdict, interlock id, spent) = x,y,e.
def sample(mode):
    if mode not in MODES:raise ValueError('unknown example')
    start={s:tuple((s,x,y,0) for x,y in LEAVES) for s in (0,1)}
    def view(w,i):
        s,x,y,e=w
        if e:return '--'
        u,v=(1-y,x) if s else (x,y)
        if mode=='alias' and s:v=0
        if i=='left':return str(u)
        if i=='right':return str(v)
        if i=='shared' or i==('odd' if s else 'even'):return str(u)+str(v)
        return '--'
    def see(w,i):
        nextw=w[:3]+(int(mode!='static'),)
        yield view(w,i),bool(mode=='early' and w[0]),nextw
    def outcome(w,a,veto):
        s,x,y,_=w
        verdict,selector=a
        live={'writer'} if verdict else set()
        if selector!=y or mode=='stale' and s==1:live.add('pending')
        block={'writer'} if veto and not(mode=='noveto' and s==1) else set()
        if mode=='stuck' and s:block.add('writer')
        if mode=='missing' and s and veto:return live,block,()
        go=int(bool(live-block))
        nxt=s^go
        if mode=='veto-escape' and veto:nxt=2
        return live,block,(nxt,)
    if mode=='veto-escape':
        # The veto itself is obeyed. Its successor, however, is blind.
        start[2]=tuple((2,x,y,1) for x,y in LEAVES)
    return dict(start=start,limit=2,ports=PORTS,actions=LEAVES,see=see,act=outcome,
                uses=lambda a:{'guard'+str(a[1])},truth=lambda w:w[1])

def solve(M,stock):
    """Descending finite horizons; each success stores one public witness."""
    X=set(M['start'])
    available=frozenset(stock)&set(M['ports'])
    levels=[]
    while True:
        @lru_cache(None)
        def plan(B,U,m):
            def ok(w,a,u):
                live,block,ys=M['act'](w,a,u)
                return (bool(live-block)==(bool(M['truth'](w)) and not u)
                        and bool(ys) and set(ys)<=X)
            for a in M['actions']:
                if M['uses'](a)<=stock and all(a[0]==M['truth'](w)
                        and all(ok(w,a,u) for u in (0,1)) for w in B):
                    return {'command':a}
            if not m:return None
            for i in sorted(U):
                children={};legal=True
                for w in B:
                    replies=list(M['see'](w,i))
                    if not replies:raise ValueError('missing channel outcome')
                    for r,leak,v in replies:
                        if leak:legal=False
                        children.setdefault(r,set()).add(v)
                if not legal:continue
                out={}
                for r in sorted(children):
                    sub=plan(frozenset(children[r]),U-{i},m-1)
                    if sub is None:break
                    out[r]=sub
                else:return {'read':i,'branches':out}
            return None
        cert={}
        for s in sorted(X):
            if not M['start'][s]:raise ValueError('empty initial set')
            p=plan(frozenset(M['start'][s]),available,M['limit'])
            if p is not None:cert[s]=p
        plan.cache_clear()
        levels.append(sorted(cert))
        if set(cert)==X:return cert,levels
        X=set(cert)

def check(M,stock,cert):
    """Independent forward traversal of returned plans on individual worlds."""
    paths=0
    for s,p in cert.items():
        for w0 in M['start'][s]:
            q=[(w0,p,())]
            while q:
                w,t,past=q.pop()
                if 'command' in t:
                    a=tuple(t['command'])
                    if a not in M['actions'] or a[0]!=M['truth'](w) or not M['uses'](a)<=stock:return False
                    for veto in (0,1):
                        on,off,Y=M['act'](w,a,veto)
                        if veto or not a[0]:
                            if not on<=off:return False
                        elif on<=off:return False
                        if not Y or any(y not in cert for y in Y):return False
                        paths+=1
                else:
                    i=t['read']
                    if i in past or i not in stock or i not in M['ports'] or len(past)>=M['limit']:return False
                    edges=list(M['see'](w,i))
                    if not edges:return False
                    for r,l,v in edges:
                        if l or r not in t['branches']:return False
                        q.append((v,t['branches'][r],past+(i,)))
    return paths>0

def audit(mode):
    M=sample(mode);ans=[];wins=0
    for r in range(len(COST)+1):
        for row in combinations(COST,r):
            P=set(row)
            q,levels=solve(M,P)
            if r==len(COST):full=levels
            if 0 not in q:continue
            if not check(M,P,q):raise ValueError('certificate')
            wins+=1
            if any(set(f['panel'])<=P for f in ans):continue
            ans.append(dict(panel=row,price=sum(COST[i] for i in P),plans=q))
    ans.sort(key=lambda x:x['price'])
    return dict(mode=mode,full_stock_trace=full,feasible=wins,minimal=ans)

if __name__=='__main__':
    print(json.dumps(audit(sys.argv[1] if sys.argv[1:] else 'normal'),indent=2))

