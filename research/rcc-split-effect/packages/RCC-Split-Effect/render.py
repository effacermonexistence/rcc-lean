"""Build an offline viewer without loading outside resources."""
from pathlib import Path
import json
root=Path(__file__).resolve().parent
def page(log):
    template=(root/"viewer.template").read_text()
    if template.count("__INPUT__")!=1:raise ValueError("template")
    rows=json.loads((log/"interruptions.json").read_text())
    return template.replace("__INPUT__",json.dumps(rows,sort_keys=True,separators=(",",":")))
if __name__=="__main__":
    with (root/"Sandbox.html").open("x") as f:f.write(page(root/"evidence"/"proof"))
