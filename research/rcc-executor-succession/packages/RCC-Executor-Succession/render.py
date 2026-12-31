from pathlib import Path
import json
from explore import require,tuples
root=Path(__file__).resolve().parent
def page(log):
    data=json.loads((log/'witnesses.json').read_text())
    ordered={ (u[2],u[3]):u for u in tuples(log/'pairs.csv') if u[:2]==(2,1) }
    require(len(ordered)==len(data['pairs'])==1024)
    for i,item in enumerate(data['pairs']):
        z=ordered[divmod(i,32)]
        require((item['ok'],item['common'],item['race'])==(z[4],z[6],z[8]))
        item['reverse']=z[5];item['delays']=list(z[9:11])
    return (root/'viewer.template').read_text().replace('__DATA__',json.dumps(data,separators=(',',':')))
if __name__=='__main__':
    with (root/'Sandbox.html').open('x') as f:f.write(page(root/'evidence/proof'))
