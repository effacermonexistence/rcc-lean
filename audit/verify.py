"""Check the frozen foundations and the new proofs in a fresh build directory."""
import argparse
import datetime as dt
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
MODULES = [
    ('original/RCCBoundary', 'RCC', 5),
    ('original/RCCScope', 'RCC', 4),
    ('original/RCCDynamics', 'RCC.Temporal', 3),
    ('RCCPremises', 'RCC.Audit', 7),
    ('RCCRecurrence', 'RCC.Horizon', 6),
    ('RCCAdoption', 'RCC.REVAS', 6),
    ('RCCChannels', 'RCC.REVAS', 6),
    ('RCCReduction', 'RCC.Reduction', 6),
    ('RCCFutureEvidence', 'RCC.Future', 5),
    ('RCCGraph', 'RCC.Future', 2),
    ('RCCExample', 'RCC.Example', 4),
]
ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}
FROZEN_ZIP = '7a67ccfc2a4f4220a491be71cff777c9d4ad0eb469bfce48db69bb4d813793a2'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def original():
    folder = ROOT / 'original'
    bundle = folder / 'RCC-Lean-4.19.0.zip'
    require(sha(bundle.read_bytes()) == FROZEN_ZIP, 'Original ZIP mismatch')
    with zipfile.ZipFile(bundle) as z:
        require(len(z.namelist()) == 8, 'Archive inventory changed')
        for name in z.namelist():
            rel = Path(name).name
            require(name == 'RCC-Lean/' + rel, 'Unexpected archive path')
            require((folder / rel).read_bytes() == z.read(name), 'Original differs: ' + rel)
    print('Original ZIP and 8 members verified:', FROZEN_ZIP)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lean', default='lean')
    exe = shutil.which(ap.parse_args().lean)
    require(exe, 'Lean 4.19.0 is required')
    lean = os.path.abspath(exe)
    print('UTC', dt.datetime.now(dt.timezone.utc).isoformat())
    original()
    expected = {name + '.lean' for name, _, _ in MODULES}
    sources = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*.lean') if '.lake' not in p.parts}
    require(sources == expected, 'Source inventory differs: ' + str(sources ^ expected))
    total = empty = 0
    with tempfile.TemporaryDirectory(prefix='rcc-replay-') as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        version = subprocess.check_output([lean, '--version'], text=True, cwd=ROOT, env=env)
        print(version.strip())
        require(re.search(r'version 4\.19\.0\b', version), 'Require Lean 4.19.0')
        print('Lean flags: -DwarningAsError=true -o <fresh>/<module>.olean')
        for module, namespace, count in MODULES:
            src = ROOT / (module + '.lean')
            data = src.read_bytes()
            text = data.decode('utf-8')
            print('\n', module + '.lean', len(data), 'bytes; SHA-256', sha(data), sep=' ')
            require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', text),
                    'Review declaration or placeholder in ' + module)
            names = [namespace + '.' + n for n in re.findall(r'^theorem (\w+)', text, re.M)]
            require(len(names) == len(set(names)) == count and
                    names == re.findall(r'^#print axioms ([\w.]+)$', text, re.M),
                    'Public theorem inventory mismatch: ' + module)
            dest = Path(tmp) / (src.stem + '.olean')
            p = subprocess.run([lean, '-DwarningAsError=true', '-o', str(dest), src.name],
                               cwd=src.parent, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(p.stdout, end='')
            print('Exit:', p.returncode)
            require(p.returncode == 0 and dest.is_file() and src.read_bytes() == data,
                    'Compilation failed or source changed: ' + module)
            for name in names:
                rgx = ("'" + re.escape(name) +
                       r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
                hits = list(re.finditer(rgx, p.stdout))
                require(len(hits) == 1, 'Missing or duplicate audit: ' + name)
                deps = {a.strip() for a in (hits[0].group(1) or '').split(',') if a.strip()}
                require(not (deps - ALLOW), 'Unexpected logical dependency: ' + name)
                total += 1
                empty += int(not deps)
    print('\nLean PASS:', total, 'public declarations;', empty, 'without axiom dependencies;',
          total - empty, 'using only allowed standard axioms.')
    print('Separate finite cross-check:', flush=True)
    subprocess.run([sys.executable, 'check_small.py'], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
