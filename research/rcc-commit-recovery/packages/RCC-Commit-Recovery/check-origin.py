"""Optional byte provenance check. Read a pinned input file; extract or execute nothing."""
from pathlib import Path
import sys, json, io, hashlib, zipfile
root = Path(__file__).resolve().parent
ref = json.loads((root / "basis.json").read_text())
def require(ok, what):
    if not ok:
        raise ValueError(what)
def archive(part, data):
    h = hashlib.sha256(data).hexdigest()
    require(h == ref["archives"][part], part)
    z = zipfile.ZipFile(io.BytesIO(data))
    require(z.testzip() is None and len(set(z.namelist())) == len(z.namelist()), part)
    print(part, len(data), h)
    return z

if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 -B check-origin.py /path/to/RCC-Effect.zip")
effect = archive("RCC-Effect.zip", Path(sys.argv[1]).read_bytes())
cross = archive("RCC-Cross-Meaning.zip", effect.read("RCC-Cross-Meaning.zip"))
meaning = archive("RCC-Meaning.zip", cross.read("RCC-Meaning.zip"))
parent = archive("RCC-Amendment-Closure.zip", cross.read("RCC-Amendment-Closure.zip"))
seen = set()
for m, digest in ref["files"].items():
    name = m + ".lean"
    if m in {"Effect", "Channels", "TwinEffect"}:
        data = effect.read(name)
    elif m == "Bridge":
        data = cross.read(name)
    elif m in {"Moving", "Unbounded", "UCB", "Meaning", "Origin", "Migration"}:
        data = meaning.read(name)
    else:
        data = parent.read("RCC-Amendment-Closure/proof/" + name)
    require(data == (root / "proof" / name).read_bytes(), name)
    require(hashlib.sha256(data).hexdigest() == digest, name)
    seen.add(m)
require(len(seen) == 44, "input count")
for z, name, local in [(effect, "effect.log", "effect.log"), (cross, "bridge.log", "bridge.log"),
                       (meaning, "replay.log", "meaning.log"), (effect, "EFFECT-SHA256SUMS", "EFFECT-SHA256SUMS")]:
    require(z.read(name) == (root / "evidence" / "upstream" / local).read_bytes(), name)
print("PASS: retained sources match 44 original modules; four accompanying log/manifest files match.")
