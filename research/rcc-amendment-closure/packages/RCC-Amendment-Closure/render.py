"""Offline UI payload. All illustrated decisions come from compared tables."""
from pathlib import Path
import json,explore
root=Path(__file__).resolve().parent
def page(folder):
    c=list(explore.data(folder/'changes.csv'))
    v=list(explore.data(folder/'votes.csv'))
    q=list(explore.data(folder/'cuts.csv'))
    explore.require(len(c)==600 and len(v)==640 and len(q)==3969)
    graphs=json.loads((folder/'witnesses.json').read_text())
    payload=dict(changes=[x[-1] for x in c],votes=[r[-1] for r in v],
                 cuts=[r[-3:] for r in q],graphs=[r['appears_reachable'] for r in graphs])
    return (root/'viewer.template').read_text().replace('__DATA__',json.dumps(payload,separators=(',',':')))
if __name__=='__main__':
    with (root/'Sandbox.html').open('x') as f:f.write(page(root/'evidence/proof'))
