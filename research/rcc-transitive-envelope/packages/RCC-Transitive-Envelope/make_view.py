import base64,json
from pathlib import Path
root=Path(__file__).resolve().parent
def render(folder):
    layers=(folder/'layers.bin').read_bytes()
    term=[list(map(int,row.split(','))) for row in (folder/'terminal.csv').read_text().splitlines()]
    if len(layers)!=188416 or len(term)!=128:raise ValueError('wrong data')
    return (root/'viewer.template').read_text().replace('__DATA__',base64.b64encode(layers).decode()).replace('__TERMINAL__',json.dumps(term,separators=(',',':')))
if __name__=='__main__':
    with (root/'Sandbox.html').open('x') as f:f.write(render(root/'evidence/proof'))
