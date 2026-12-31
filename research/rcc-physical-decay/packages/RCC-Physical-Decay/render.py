from pathlib import Path
from fractions import Fraction as F
import json
from simulate import check,read
root=Path(__file__).resolve().parent
def dashboard(log):
    curves=json.loads((log/'sensitivity.json').read_text())
    rows=iter(read(log/'curves.csv'))
    data=[]
    for i in curves:
        x=[]
        for t in range(51):
            r,c,v,e,p,q,j,passed=next(rows)
            check((r,c,v,j)==(i['R_ohm'],i['C_uF'],i['V_mV'],t))
            upper=F(e)*F(p,q)**j
            check((upper<100)==bool(passed))
            x.append([round(float(upper),6),passed])
        data.append([r,c,v,i['total_slots'],x])
    witness=[row for row in read(log/'windows.csv') if row[:7]==(2,1,0,0,0,1,1)]
    check([r[8] for r in witness]==[1,2,2])
    names={(3,0,0,2,3):'base',(1,0,0,2,3):'clock',(3,0,1,2,3):'last',(6,0,0,2,3):'off'}
    layouts={names[r[:5]]:r[5:] for r in read(log/'boards.csv') if r[:5] in names}
    check(len(layouts)==4)
    body=dict(curves=data,layouts=layouts,merge=[r[8] for r in witness])
    return (root/'viewer.template').read_text().replace('__PAYLOAD__',json.dumps(body,separators=(',',':')))
if __name__=='__main__':
    with (root/'Sandbox.html').open('x') as f:f.write(dashboard(root/'evidence/proof'))
