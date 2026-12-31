"""Reproducible offline view of the recorded examples."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def page(log):
    fields = ("summary", "transaction", "counterexample", "palette")
    payload = {k: json.loads((log / (k + ".json")).read_text()) for k in fields}
    template = (ROOT / "viewer.template").read_text()
    if template.count("__DATA__") != 1:
        raise ValueError("invalid template")
    return template.replace("__DATA__", json.dumps(payload, sort_keys=True, separators=(",", ":")))

if __name__ == "__main__":
    with (ROOT / "Sandbox.html").open("x") as html:
        html.write(page(ROOT / "evidence" / "proof"))
