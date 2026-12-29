"""Deterministic finite examples. Default mode compares, never overwrites.
Use --export NEW_DIRECTORY to materialize the figures and CSV outside the checkout.
"""
import csv,io,itertools,sys
from pathlib import Path
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parent

def csvfile(rows):
    buf=io.StringIO();csv.writer(buf,lineterminator='\n').writerows(rows);return buf.getvalue()

def widths(n):
    p=1;fan=[]
    for i in range(1,n+1):
        b=3 if 3*p<=1<<i else 1
        fan.append(b);p*=b
    return fan

def need(fan,c):
    u=1
    for b,j in zip(fan[::-1],c[::-1]):u=(b*u+(1<<j)-1)>>j
    return u

def trace(fan,c,k):
    for b,j in zip(fan,c):k=(k<<j)//b
    return k

def curves():
    rows=[['h','bare_K','log_K','twice_log_K','unit_bits','log_bits','twice_log_bits','twice_log_rate']]
    fan=widths(4096)
    for j in range(13):
        h=1<<j
        amounts=[]
        for a in (0,1,2):
            d=[i+a*i.bit_length() for i in range(h+1)]
            c=[r-l for r,l in zip(d[1:],d)]
            amounts.append(need(fan[:h],c))
        assert amounts[2]==1
        rows.append([h,*amounts,h,h+h.bit_length(),h+2*h.bit_length(),str(F(h,h+2*h.bit_length()))])
    return rows

def frontier():
    rows=[['target','units_I','units_B','units_C','checks_V','lanes_P','reserved_memory','feasible_under_caps']]
    # Independent divisible supplies, fixed integer lane and workspace sizes.
    for i in range(25):
        r=F(i,4)
        req=[c*r for c in (2,3,5,1)]
        lanes=(3*i+3)//4
        rows.append([str(r),*map(str,req),lanes,4*lanes,
            int(all(a<=b for a,b in zip(req,[8,15,20,6])) and lanes<=10 and 4*lanes<=36)])
    assert max(F(row[0]) for row in rows[1:] if row[-1])==3
    return rows

def svg(title,desc,series,ticks,values,ymax,log=False):
    parts=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 480" role="img">',
        '<title>'+title+'</title><desc>'+desc+'</desc>',
        '<rect width="960" height="480" fill="#fbfaf7"/>',
        '<g font-family="Arial, sans-serif" fill="#14293d">',
        '<text x="56" y="51" font-size="25" font-weight="bold">'+title+'</text>',
        '<text x="56" y="79" font-size="16">'+desc+'</text>']
    def xx(x):return 78+816*x/12
    def yy(y):return 386-244*y/ymax
    for a,text in values:
        y=yy(a)
        parts.append(f'<path d="M78 {y:.2f} H894" stroke="#d4d9db"/><text x="64" y="{y+5:.2f}" text-anchor="end" font-size="15">{text}</text>')
    for a,text in ticks:
        parts.append(f'<text x="{xx(a):.2f}" y="411" text-anchor="middle" font-size="15">{text}</text>')
    for j,(name,data,color) in enumerate(series):
        parts.append(f'<circle cx="{80+j*275}" cy="110" r="5" fill="{color}"/><text x="{94+j*275}" y="115" font-size="16">{name}</text>')
        pts=' '.join(f'{xx(x):.2f},{yy(y):.2f}' for x,y in data)
        parts.append(f'<polyline points="{pts}" fill="none" stroke="{color}" stroke-width="3.5"/>')
        for x,y in data:parts.append(f'<circle cx="{xx(x):.2f}" cy="{yy(y):.2f}" r="3.7" fill="{color}"/>')
    parts.append('<text x="486" y="454" text-anchor="middle" font-size="16">'+('Horizon H · doubling steps' if log else 'Time · ticks')+'</text></g></svg>')
    return '\n'.join(parts)+'\n'

def plots():
    rows=curves()
    c=svg('Full tree / delivered stages per bit','Finite ratios H / d(H). The grey reference is not a feasible infinite unit calendar.',
          [(name,[(i,float(F(row[0],row[j]))) for i,row in enumerate(rows[1:])],color)
           for j,name,color in [(4,'Unit reference','#8b929a'),(5,'Log bonus · fails in limit','#aa3759'),(6,'Twice log · feasible','#00695a')]],
          [(i,str(1<<i)) for i in range(0,13,2)],[(k/4,str(k/4)) for k in range(5)],1,True)
    q=svg('Capacity matching / why a mean rate is not a deadline','Work left after service. Each slot receives 2 units. Service per tick is indicated below.',
          [(name,[(i,i*(2-s)) for i in range(13)],color)
           for name,s,color in [('Service 0 · starvation',0,'#aa3759'),('Service 1 · lag grows',1,'#a75a09'),('Service 2 · clears',2,'#00695a')]],
          [(i,str(i)) for i in range(0,13,2)],[(i,str(i)) for i in range(0,25,6)],24)
    return {'critical.csv':csvfile(rows),'frontier.csv':csvfile(frontier()),'critical.svg':c,'backlog.svg':q}

def manuscript():
    # Reconstruct every numerical row in section 08 from the integer oracle.
    rows={r[0]:r for r in curves()[1:]}
    def row(r):
        return ' & '.join(map(str,r[:4]))+' & $'+str(r[0])+'/'+str(r[6])+'$'+chr(92)*2
    paper=(ROOT.parent/'paper/sustainable.tex').read_text()
    lines=paper.split('\\midrule\n',1)[1].split('\\bottomrule',1)[0].splitlines()
    assert lines==[row(rows[i]) for i in [8,64,512,4096]],'table and oracle differ'

def checks():
    clocks=0
    for n in range(9):
        b=widths(n)
        for c in itertools.product(range(3),repeat=n):
            k=need(b,c)
            assert trace(b,c,k)>0 and trace(b,c,k-1)==0
            if n:
                for i in range(n-1):
                    if c[i+1]:
                        new=list(c);new[i]+=1;new[i+1]-=1
                        assert need(b,new)<=k
            clocks+=1
    lanes=0
    for p,L in itertools.product(range(4),range(1,4)):
        for delta in itertools.product(range(3),repeat=5):
            X=[0]
            for a in delta:X.append(X[-1]+a)
            f=[0]
            for t in range(1,6):f.append(min(X[t],f[t-L]+p) if t>=L else 0)
            # Separate exact finite search over nondecreasing departures.
            def visit(path):
                t=len(path)
                if t==6:return
                top=min(X[t],path[t-L]+p) if t>=L else 0
                for x in range(path[-1],top+1):
                    assert x<=f[t]
                    visit(path+[x])
            visit([0]);lanes+=1
            assert all(u<=v for u,v in zip(f,f[1:]))
    hazards=0
    for hs in itertools.product([F(0),F(1,5),F(1,2),F(1)],repeat=5):
        S=F(1)
        for x in hs:S*=1-x
        assert S*sum(hs)<=1-S<=sum(hs)
        hazards+=1
    print('RCC18: schedules',clocks,'lane envelopes',lanes,'hazard tuples',hazards)

if __name__=='__main__':
    if not __debug__:raise SystemExit('assertions required')
    checks()
    if len(sys.argv)==3 and sys.argv[1]=='--export':
        folder=Path(sys.argv[2]);folder.mkdir()
        for n,s in plots().items():(folder/n).write_bytes(s.encode())
    else:
        manuscript()
        for n,s in plots().items():assert s.encode()==(ROOT/'figures'/n).read_bytes(),n
        print('Critical-rate plots and resource table: exact source match.')
