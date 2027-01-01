"""Finite comparison with explicit input keys; uses integers, not floats."""
import hashlib,json,itertools as it,csv
from pathlib import Path
def require(x,msg="mismatch"):
    if not x:raise ValueError(msg)
def digest(x):return hashlib.sha256(x).hexdigest()
def save(p,x):
    with p.open("x") as f:json.dump(x,f,sort_keys=True,indent=2);f.write("\n")
def read(p):
    with p.open() as f:
        for row in csv.reader(f):yield tuple(map(int,row))
def mat(x,y,a):
    return (2*x+3*y,x+2*y) if a else (2*x+y,3*x+2*y)
def wave(j):return (0,1,0,-1)[j%4]
def verify(b,out):
    counts={}
    def grid(name,keys):
        n=0
        for spec,r in zip(keys,read(b/(name+".csv")),strict=True):
            n+=1
            require(r[:len(spec)]==spec,("identity",name,spec,r))
            yield spec,r[len(spec):]
        counts[name]=n
    types=[0,0,0]
    for (m,a,d,u,v),r in grid("matrix",((m,*row) for m in range(2,7)
           for row in it.product(range(m),range(m),range(7),range(7)))):
        x,y,p,q=r
        gap=(m-a)*(m-d)-u*v
        require((p,q)==(a*x+u*y,v*x+d*y) and m*x-p==m*y-q==gap and x*y>0)
        # Exhaustive small weights. Necessity and the finite witness
        # bound follow from the separate full Lean theorem.
        direct=any(a*w+u*z<m*w and v*w+d*z<m*z
                   for w,z in it.product(range(1,m+7),repeat=2))
        require(direct==(gap>0))
        types[(gap>0)-(gap<0)+1]+=1
    switches=0;eligible=0
    for (id,),r in grid("switch",it.product(range(4096))):
        x,y=2,3
        digits=[(id>>j)&1 for j in range(12)]
        for a in digits:x,y=mat(x,y,a)
        e=x*x+y*y
        require(r==(x,y,e))
        blocks=[len(list(s)) for _,s in it.groupby(digits)]
        if min(blocks[:-1],default=3)>=3:
            eligible+=1
            require(e<=2*16**12*13)
        if e>16**12*13:switches+=1
    x=y=0
    for (h,n),r in grid("paths",it.product(range(1,7),range(49))):
        if not n:x,y=2,3
        else:x,y=mat(x,y,((n-1)//h)%2==0)
        require(r==(x,y,4**n))
    can=[]
    for (m,n),(ok,) in grid("views",it.product(range(4),range(256))):
        matches=any(all(((n>>x)&1)==((word>>(x&m))&1) for x in range(8)) for word in range(16))
        require(matches==ok)
        if ok:can.append(m)
    check=[can.count(i) for i in range(4)];require(check==[2,4,4,16])
    compatible=0
    functions=list(it.product(range(2),repeat=2))
    def table(i):return functions[(i%2)*2+i//2]
    for (a,g,h),r in grid("purpose",it.product(range(4),repeat=3)):
        output=tuple(table(a)[table(h)[table(g)[x]]] for x in range(2))
        require(output==r)
        compatible+=int(output==table(a))
    scores=set()
    for (i,),(s,) in grid("identity",it.product(range(243))):
        require(s==sum(i//3**k%3 for k in range(5)))
        scores.add(s)
    for (j,),r in grid("motion",it.product(range(2,19))):
        x=j**(2*j)
        require(r==(j*wave(j),j*2**j*wave(j),j**2*(16 if j%2 else 2)**j,x,x))
    for (e,d,b0,j),(v,) in grid("phase",it.product(range(1,8),range(1,7),range(8),range(4))):
        require(v==e*(d+b0*wave(j)))
    for (a,v,z,n),r in grid("fit",it.product(range(1,6),range(1,10),range(2,6),range(8))):
        require(r==(a*wave(v*n),z**n))
    for (n,),r in grid("ensemble",it.product(range(7))):
        m=2*4**n;require(r==(m,m*(-1)**n,m,0,2**n))
    for (k,),r in grid("density",it.product(range(1024))):
        wi=[k//4**j%4 for j in range(5)]
        e=sum(wi);q=sum(a*a for a in wi)
        require(r==(e,q,5*q-e*e))
    result=dict(rows=sum(counts.values()),grids=counts,disagreements=0,
        matrix_classes=dict(supercritical=types[0],critical=types[1],contracting=types[2]),
        expanding_at_12=switches,dwell3_eligible_prefixes=eligible,
        readable_boolean_tasks=check,compatible_engines=compatible,distinct_scalar_scores=len(scores))
    require(result["rows"]==13963)
    save(out/"summary.json",result)
    return result
