"""Run from this directory with Lean 4.19.0 on PATH or --lean /path/to/lean.
No downloads, persistent build cache, or third-party Python packages needed.
"""
import argparse
import datetime
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
FILES = {
    "RCCBoundary": [
        "RCC.noUniformGuarantee", "RCC.someTaskCannotBeGuaranteed", "RCC.exactCriterion",
        "RCC.partialAccessCanStillBeExact", "RCC.hiddenTargetCannotBeGuaranteed"
    ],
    "RCCScope": [
        "RCC.familyCriterion", "RCC.separatingFamilyBarrier",
        "RCC.restrictedFamilyExact", "RCC.soundGateMustHold"
    ],
    "RCCDynamics": [
        "RCC.Temporal.possiblePersistentFailure", "RCC.Temporal.possiblePersistentSuccess",
        "RCC.Temporal.recurrenceBoundary"
    ],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", default="lean")
    cli = shutil.which(ap.parse_args().lean)
    if not cli:
        raise SystemExit("Lean 4.19.0 not found")
    lean = os.path.abspath(cli)
    print("UTC:", datetime.datetime.now(datetime.timezone.utc).isoformat())
    with tempfile.TemporaryDirectory(prefix="rcc-check-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        version = subprocess.check_output([lean, "--version"], cwd=ROOT, env=env, text=True)
        print(version.strip())
        if not re.search(r"version 4\.19\.0\b", version):
            raise SystemExit("Use Lean 4.19.0 to reproduce this check")
        n = 0
        for module, names in FILES.items():
            src = ROOT / (module + ".lean")
            raw = src.read_bytes()
            print("\n" + src.name, len(raw), "bytes  sha256", hashlib.sha256(raw).hexdigest())
            if re.search(rb"\b(sorry|admit|axiom|unsafe)\b", raw):
                raise SystemExit("Check declaration or proof placeholder: " + src.name)
            cmd = [lean, "-DwarningAsError=true", "-o", str(Path(tmp) / (module + ".olean")), src.name]
            proc = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True)
            print(proc.stdout, end="")
            print("lean exit:", proc.returncode)
            if proc.returncode or raw != src.read_bytes():
                raise SystemExit("Rejected: " + src.name)
            for name in names:
                pattern = ("'" + re.escape(name) +
                           r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
                matches = list(re.finditer(pattern, proc.stdout))
                if len(matches) != 1:
                    raise SystemExit("Missing or ambiguous axiom receipt: " + name)
                deps = {x.strip() for x in (matches[0].group(1) or "").split(",") if x.strip()}
                if deps - ALLOWED:
                    raise SystemExit("Unexpected dependency: " + name)
                n += 1
        print("\nPASS:", n, "public theorems; no placeholders or non-allowlisted axiom dependencies.")


if __name__ == "__main__":
    main()
