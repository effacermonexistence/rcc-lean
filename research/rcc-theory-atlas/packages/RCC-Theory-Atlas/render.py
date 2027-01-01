"""Render only the archived, integer-valued records. No network."""
from pathlib import Path
import json
def page(log:Path)->str:
    tables={}
    for name in ('paths','motion','ensemble'):
        tables[name]=[r.split(',') for r in (log/(name+'.csv')).read_text().splitlines()]
    template=Path(__file__).with_name('viewer.template').read_text()
    return template.replace('__ROWS__',json.dumps(tables,separators=(',',':')))
if __name__=='__main__':
    d=Path(__file__).resolve().parent
    with (d/'Sandbox.html').open('x') as f:f.write(page(d/'evidence/proof'))
