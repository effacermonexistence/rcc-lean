"""Checks raw data, the actual Lean literals, independent arithmetic and roundtrip."""
from pathlib import Path
import tempfile,json,shutil
from capture import check,ROOT,sha,MODES,collect
import gpu, gpubinding, evidence

def run(d,restored,live=False):
    c=d/'contact';g=d/'gpu'
    results=evidence.audit(c)
    check(results==json.loads((ROOT/'evidence/observations.json').read_text()),'CPU record drift')
    device=gpu.audit(g,(c/'device.rom').read_bytes())
    expected=json.loads((ROOT/'evidence/gpu-summary.json').read_text())
    check({k:{f:w for f,w in v.items() if f!='board'} for k,v in expected.items()}==
          {k:{f:w for f,w in v.items() if f!='board'} for k,v in device.items()},'GPU record drift')
    check((ROOT/'proof/Capture.lean').read_text()==evidence.render(c),'pipe to Lean')
    check((ROOT/'proof/DeviceCapture.lean').read_text()==gpubinding.render(g),'Metal to Lean')
    raw=[evidence.observed(c,m) for m in MODES]
    for m in ('queued','recheck'):raw+=list(evidence.folded(c,m))
    raw += [gpu.measured(g,m) for m in gpu.names]
    check(b''.join(raw)==restored,'Lean to raw evidence')
    if live:
        for folder,globs in [(c,('*.events','*.decisions','*.inputs','*.loaded','*.rom')),
                             (g,('*.before','*.after','*.bin'))]:
            for pattern in globs:
                files=list(folder.glob(pattern));check(files and {x.name for x in files}==
                    {x.name for x in (ROOT/'evidence'/folder.name).glob(pattern)})
                for f in files:check(f.read_bytes()==(ROOT/'evidence'/folder.name/f.name).read_bytes(),f.name)
    return dict(observation_bytes=len(restored),observation_digest=sha(restored),
        cpu_grid=4096,history_preparations=9,history_targets=4608,
        sequence_frames=10240,stale_sequence_mismatch=results['queued']['reachable']['output_mismatch'],
        gpu_grid_per_mode=4096,gpu_actual_stores={m:d['stores'] for m,d in device.items()},
        gpu_mismatches={m:d['mismatches'] for m,d in device.items()})

def adverse(data):
    tests=[]
    with tempfile.TemporaryDirectory() as w:
        d=Path(w)
        for k in ('contact','gpu'):shutil.copytree(ROOT/'evidence'/k,d/k)
        run(d,data)
        for name in ('contact/grid.nominal.events','contact/release.queued.events',
                     'contact/history.recheck.decisions','contact/history.queued.events',
                     'contact/nominal.loaded','contact/credits.inputs',
                     'gpu/stale.after','gpu/point.before','gpu/point.after','gpu/input.bin'):
            f=d/name;raw=f.read_bytes();buf=bytearray(raw)
            p=16384 if name.endswith(('after','before')) else 0
            buf[p]^=1;f.write_bytes(buf)
            if name.endswith(('after','before')):
                # Also repair the local checksum so a hash-only comparison would pass.
                j=d/'gpu/gpu.json';old=j.read_text()
                j.write_text(old.replace(sha(raw),sha(buf)))
            try:run(d,data)
            except (RuntimeError,ValueError):tests.append(name)
            else:raise ValueError('mutation accepted: '+name)
            f.write_bytes(raw)
            if name.endswith(('after','before')):j.write_text(old)
        try:run(d,bytes([data[0]^1])+data[1:])
        except (RuntimeError,ValueError):tests.append('Lean roundtrip')
        else:raise ValueError('changed proof data accepted')
    return tests

def repeat(path,restored):
    path.mkdir(mode=0o700)
    collect(path/'contact');gpu.build(path/'gpu')
    result=run(path,restored,True)
    print('Fresh native and Metal readback matches every stored input and output byte.',flush=True)
    return result
