"""Embed the checked fixture tables without a web server."""
import json
from pathlib import Path
from explore import read,require
root=Path(__file__).resolve().parent
def page(log):
    raw=read(log/'logs.csv')
    require(len(raw)==4096)
    codes=[]
    for n,(i,j,k,a,b,c,naive,*_) in enumerate(raw):
        require(n==256*i+16*j+k)
        codes.append(a+2*b+4*c+8*naive)
    traces=json.loads((log/'schedules.json').read_text())
    data=dict(table=codes,times=[dict(label=r['mode'],effects=[e['t'] for e in r['trace'] if e['origin_of_effect']]) for r in traces])
    return (root/'viewer.template').read_text().replace('__DATA__',json.dumps(data,separators=(',',':')))
if __name__=='__main__':
    with (root/'Sandbox.html').open('x') as f:f.write(page(root/'evidence/proof'))
