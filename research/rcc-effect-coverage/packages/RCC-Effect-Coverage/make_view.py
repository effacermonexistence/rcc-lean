from pathlib import Path
import json
root=Path(__file__).resolve().parent
def render(log):
    raw=json.loads((log/'profiles.json').read_text())
    t=(root/'viewer.template').read_text()
    if t.count('__PAYLOAD__')!=1:raise ValueError('viewer token')
    return t.replace('__PAYLOAD__',json.dumps(raw,sort_keys=True,separators=(',',':')).replace('<','\\u003c'))
if __name__=='__main__':
    with (root/'Sandbox.html').open('x') as f:f.write(render(root/'evidence/proof'))
