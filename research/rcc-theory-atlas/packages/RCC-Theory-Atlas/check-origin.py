"""Check the unchanged inputs directly against the public parent archive. No extraction."""
import hashlib, json, sys, zipfile
from pathlib import Path
root=Path(__file__).resolve().parent
def h(b):return hashlib.sha256(b).hexdigest()
def check(test,msg):
    if not test:raise ValueError(msg)
if len(sys.argv)!=2:raise SystemExit("python3 -B check-origin.py /path/to/RCC-Control-Synthesis.zip")
inp=Path(sys.argv[1])
ref=json.loads((root/"basis.json").read_text())
check(h(inp.read_bytes())==ref["archive_sha256"],"archive")
with zipfile.ZipFile(inp) as z:
    check(z.testzip() is None and len(z.namelist())==len(set(z.namelist()))==138,"entries")
    def fetch(k):return z.read("RCC-Control-Synthesis/"+k)
    manifest=fetch("SHA256SUMS.txt")
    listed={}
    for l in manifest.decode().splitlines():
        sha,k=l.split("  ",1)
        check(k not in listed and h(fetch(k))==sha,k)
        listed[k]=sha
    check(len(listed)==137,"count")
    check(manifest==(root/"evidence/origin/parent.sha256").read_bytes(),"manifest")
    for k,v in [("Reject.lean","Reject.lean.txt"),("evidence/proof/index.json","index.json")]:
        check(fetch(k)==(root/"evidence/origin"/v).read_bytes(),v)
    src={k for k in listed if k.startswith("proof/") and k.endswith(".lean")}
    check(src=={"proof/"+m+".lean" for m in ref["files"]} and len(src)==98,"sources")
    for m,sha in ref["files"].items():
        k="proof/"+m+".lean"
        check(listed[k]==sha and fetch(k)==(root/k).read_bytes(),k)
    print("Parent archive:",ref["archive_sha256"])
    print("PASS: 138 files; 98 identical proof modules, parent manifest, original controls and index verified.")
