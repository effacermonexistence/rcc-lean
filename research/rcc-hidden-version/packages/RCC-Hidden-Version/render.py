"""Offline replay, generated only from checked finite rows."""
import csv, json
from pathlib import Path
root=Path(__file__).resolve().parent
def page(log):
    template=(root/'viewer.template').read_text()
    if template.count('__CYCLES__')!=1:raise ValueError('template')
    with (log/'cycles.csv').open() as f:
        rows=[list(map(int,row)) for row in csv.reader(f)]
    return template.replace('__CYCLES__',json.dumps(rows,separators=(',',':')))
if __name__=='__main__':
    with (root/'Sandbox.html').open('x') as f:f.write(page(root/'evidence'/'proof'))
