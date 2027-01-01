"""Render the bilingual timeline and executable reading aid without network access."""
import json,csv
from pathlib import Path
root=Path(__file__).resolve().parent
def page(log):
    f=(root/"viewer.template").read_text()
    if f.count("__DATA__")!=1:raise ValueError("template")
    def rows(name):
        with (log/(name+".csv")).open() as stream:return [list(map(int,row)) for row in csv.reader(stream)]
    data={"rates":rows("rates"),"deadlines":"".join(str(r[-1]) for r in rows("deadlines"))}
    return f.replace("__DATA__",json.dumps(data,separators=(",",":")))
if __name__=="__main__":
    with (root/"Sandbox.html").open("x") as f:f.write(page(root/"evidence"/"proof"))
