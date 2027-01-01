"""Offline model only. No commands are transmitted."""
import itertools,json,sys
def analyze(states,ok):
    W=set(ok)
    removed=[sorted(set(states)-W)]
    while True:
        p={s:next((a for a,Y in states[s]['updates'].items() if Y and set(Y)<=W),None)
           for s in sorted(W)}
        if None not in p.values():return p,removed
        dead={s for s in W if p[s] is None}
        removed.append(sorted(dead))
        W-=dead
def design(d):
    S=d['states']; t=d['deadline']; u=d['read']; v=d['act']
    if not S or d['start'] not in S or any(type(x)!=int or x<0 for x in (t,u,v)):raise ValueError('invalid input')
    for s,x in S.items():
        if type(x['routes'])!=int or x['routes']<1:raise ValueError(s)
        for a,Y in x['updates'].items():
            if not a or not isinstance(Y,list) or not set(Y)<=set(S):raise ValueError(a)
    out=[]
    for m in range(min(t,max(x['routes'] for x in S.values()).bit_length())+1):
        # Do not combine a long read path with a long action path if the deadline forbids it.
        need={s:min(((x['routes']+(1<<r)-1)//(1<<r) for r in range(m+1)
                   if x['routes'] <= (1<<r)*(t-r)),default=None) for s,x in S.items()}
        for n in sorted({i for i in need.values() if i is not None}):
            p,removed=analyze(S,{s for s,y in need.items() if y is not None and y<=n})
            if d['start'] in p:
                if not out or n<out[-1]['acts']:
                    out.append(dict(reads=m,acts=n,cost=m*u+n*v,policy=p,removed=removed))
                break
    return dict(frontier=out,minimum=min(out,key=lambda x:x['cost'],default=None))
def test():
    count=0
    for N,A in [(2,2),(3,1)]:
        V=range(N)
        sets=[{i for i in V if j>>i&1} for j in range(1<<N)]
        for z in itertools.product(sets,repeat=N*A):
            S={i:{'updates':{a:z[A*i+a] for a in range(A)}} for i in V}
            for ok in sets:
                oracle=set().union(*(W for W in sets if W<=ok and all(
                    any(Y and Y<=W for Y in S[i]['updates'].values()) for i in W)))
                p,_=analyze(S,ok)
                assert set(p)==oracle and all(S[i]['updates'][a]<=oracle for i,a in p.items())
                count+=1
    print(count,'graph/stop-set cases match exhaustive subset oracle')
    d=json.load(open('example.json'))
    r=design(d)['minimum']
    assert (r['cost'],r['policy']['base'])==(13,'guarded')
    del d['states']['base']['updates']['guarded']
    assert design(d)['minimum'] is None
    d['deadline']=6
    assert design(d)['minimum']['cost']==16
    print('deadline 5 guarded 13, fast-only infeasible, deadline 6 fast-only 16: PASS')
if __name__=='__main__':
    if sys.argv[1]=='--test':test()
    else: print(json.dumps(design(json.load(open(sys.argv[1]))),indent=2))
