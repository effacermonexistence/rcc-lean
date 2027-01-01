"""Render the replay viewer from the ordered captured records and verdicts."""
import json,csv,itertools
from pathlib import Path
root=Path(__file__).resolve().parent
def page(log):
    template=(root/"viewer.template").read_text()
    if template.count("__TABLE__")!=1:raise ValueError("bad template")
    data=[]
    with (log/"trials.csv").open() as f,(log/"verdicts.csv").open() as g:
        for spec,x,y in zip(itertools.product(range(7),range(2),range(5),range(4),range(3),range(9),range(3)),csv.reader(f),csv.reader(g),strict=True):
            if tuple(map(int,x[:7]))!=spec or x[:7]!=y[:7]:raise ValueError("key")
            row="".join(format(int(k),"x") for k in x[7:]+y[7:])
            if len(row)!=13:raise ValueError("record")
            data.append(row)
    return template.replace("__TABLE__",json.dumps("".join(data)))
if __name__=="__main__":
    with (root/"Sandbox.html").open("x") as f:f.write(page(root/"evidence"/"proof"))
