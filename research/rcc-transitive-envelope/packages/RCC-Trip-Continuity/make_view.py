from pathlib import Path
import json,csv,base64
root=Path(__file__).resolve().parent
def render(evidence):
    found={}
    with (evidence/'sweep.csv').open() as f:
        for row in list(csv.reader(f))[1:]:
            k=':'.join(row[:5])
            path=[int(i) for i in row[-1].split()]
            if k in found or (row[5]=='FAIL')!=bool(path):raise ValueError(k)
            found[k]=path
    if len(found)!=5760:raise ValueError('case grid')
    return (root/'viewer.template').read_text().replace('__DATA__',json.dumps(found,separators=(',',':'))).replace('__TABLE__',base64.b64encode((evidence/'transition.bin').read_bytes()).decode())
if __name__=='__main__':
    with (root/'Sandbox.html').open('x') as f:f.write(render(root/'evidence'))
