#!/usr/bin/env python3
"""Offline inventory for the pinned research.zip; stdout JSON only. Python 3.9+.
No extraction, imports from the package, or execution of archive content.
--siblings ROOT additionally checks local source copies and the two adjacent archives.
"""
import argparse
import collections
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile

PIN = 'c4f7f995646ff8242541f371d6bd81e5a65445d46dfba372b861e5e3a8d690a9'
Q, R, F = ('RCC-RSI-' + s for s in ('Quiescence', 'Revelation', 'Fault-Invariant'))
AX = {'propext', 'Classical.choice', 'Quot.sound'}
D = 'evidence/logs/'
def require(test, what):
    if not test:
        raise ValueError(what)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def unpack(b):
    """Reading each entry through EOF checks its CRC, even for nested references."""
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        rows = {}
        for obj in z.infolist():
            n = obj.filename
            p = PurePosixPath(n)
            require(n not in rows and not p.is_absolute() and '..' not in p.parts
                    and '\\' not in n and not stat.S_ISLNK(obj.external_attr >> 16), n)
            rows[n] = z.read(obj)
        return rows

def package(b, rec):
    require(len(b) == rec['bytes'] and sha(b) == rec['sha256'], rec['path'])
    rows = unpack(b)
    require(len(rows) == rec['members'], rec['path'])
    roots = {n.split('/')[0] for n in rows}
    require(len(roots) == 1, 'expected a single package prefix')
    root = roots.pop()
    files = {n[len(root)+1:]: val for n, val in rows.items()}
    manifest = 'SHA256SUMS.txt'
    indexed = {}
    for line in files[manifest].decode().splitlines():
        digest, n = line.split(maxsplit=1)
        n = n.removeprefix('./')
        require(n not in indexed, 'duplicate: ' + n)
        indexed[n] = digest
    got = {n: sha(v) for n,v in files.items() if n != manifest}
    require(got == indexed, root + ' content hash or membership mismatch')
    if 'manifest_verified' in rec:
        require(len(indexed) == rec['manifest_verified'], 'snapshot count')
    return root, files, dict(archive=rec['path'], root=root, sha256=sha(b), bytes=len(b),
                              members=len(rows), manifest_entries=len(indexed))

def clean(src):
    """Mask nested block comments, line comments and strings, keeping line numbers."""
    i = level = 0
    text = []
    while i < len(src):
        pair = src[i:i+2]
        if pair == '/-':
            level += 1
            i += 2
            text.append(' ')
        elif level and pair == '-/':
            level -= 1
            i += 2
        elif level:
            if src[i] == '\n':
                text.append('\n')
            i += 1
        elif pair == '--':
            i = src.find('\n', i)
            if i == -1:
                break
        elif src[i] == '"':
            i += 1
            while i < len(src) and src[i] != '"':
                if src[i] == '\n':
                    text.append('\n')
                i += 2 if src[i] == '\\' else 1
            i += 1
        else:
            text.append(src[i])
            i += 1
    require(level == 0, 'unbalanced block comment')
    return ''.join(text)

def declarations(b):
    """Source spellings only: scoped to the formatting of this pinned corpus."""
    stack = []
    for i, raw in enumerate(clean(b.decode()).splitlines(), 1):
        line = raw.strip()
        if line.startswith(('namespace ', 'section ')) or line == 'section':
            k, *tail = line.split()
            stack.append((tail[0] if tail else '', k == 'namespace'))
        elif line == 'end' or line.startswith('end '):
            nm, _ = stack.pop()
            require(line == 'end' or line == 'end ' + nm, 'scope ' + line)
        m = re.match(r'^(private )?(theorem|lemma)\s+([^\s:({\[]+)', line)
        if m:
            name = '.'.join([s for s,ns in stack if ns] + [m[3]])
            yield name, i, bool(m[1])
        else:
            require(not re.search(r'\b(theorem|lemma)\b', line), 'unparsed ' + line)
    # A Lean module may end inside a namespace; scope never crosses files.

def theorem_inventory(files):
    """Index and transitive dependencies are archival cross-checks, not fresh proofs."""
    mods = {n:sha(b) for n,b in files.items()
            if n.endswith('.lean') and n.startswith(('base/', 'lean/'))}
    index = json.loads(files[D + 'INDEX.json'])
    log = files[D + 'Closure.log'].decode().splitlines()
    scanned = {}
    for n,h in mods.items():
        for name,i,private in declarations(files[n]):
            require(not private and name not in scanned, name)
            scanned[name] = (n, i, h)
    listed = {}
    require(len(index) == len(log), 'log count')
    for (name, row), entry in zip(index.items(), log):
        n,i,h = row['file'], row['line'], row['sha256']
        require(mods[n] == h, 'module hash: ' + n)
        if row['kind'] in ['theorem','lemma']:
            listed[name] = (n,i,h)
        require(entry.startswith("'" + name + "' "), 'log order: ' + name)
        used = ([] if entry.endswith('does not depend on any axioms') else
                entry.split('depends on axioms: [')[1].removesuffix(']').split(', '))
        require(set(used) == set(row['axioms']) and set(used) <= AX, name + ' dependency')
    require(scanned == listed, 'index differs from source')
    summary = dict(index_names=len(index), archived_axiom_log_matches=len(log))
    for key in ('base', 'lean'):
        subset = [n for n in mods if n.startswith(key + '/')]
        summary[key] = dict(modules=len(subset),
            theorems=sum(n in subset for n,_,_ in scanned.values()))
    return mods, scanned, summary

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--siblings', type=Path, help='optional local root')
    a = parser.parse_args()
    b = a.archive.read_bytes()
    require(sha(b) == PIN, 'research.zip does not match pinned SHA-256')
    payload = unpack(b)
    sources = json.loads(payload['sources.json'])
    primary = sources['archives']
    require(len(primary) == 18 and len(payload) == 20 and
            set(payload) == {v['path'] for v in primary} | {'HANDOFF.ko.md','sources.json'},
            'outer membership')
    result = dict(archive_sha256=PIN, bytes=len(b), packages=[], adjacent=[],
        scope='Pinned bytes, direct manifests, recursive ZIP CRC, lexical declaration names. No Lean execution.',
        embedded={n:sha(payload[n]) for n in ['HANDOFF.ko.md','sources.json']})
    if a.siblings:
        for n in result['embedded']:
            require((a.archive.parent / n).read_bytes() == payload[n], 'sidecar ' + n)
        result['sidecars_match'] = True
    modules = {}
    direct = {}
    known = {}
    nested = {}
    def descend(contents, prefix, paths):
        for n,v in contents.items():
            if n.endswith('.zip'):
                h = sha(v)
                if h not in nested:
                    nested[h] = unpack(v)
                descend(nested[h], prefix + n + '!', paths)
            if n.endswith('.lean') and 'evidence' not in PurePosixPath(n).parts:
                h = sha(v)
                if h not in modules:
                    modules[h] = list(declarations(v))
                paths[prefix+n] = h
    paths = {}
    for rec in primary + (sources['adjacent_work_not_attributed_to_exp'] if a.siblings else []):
        n = rec['path']
        inside = n in payload
        raw = payload[n] if inside else (a.siblings / n).read_bytes()
        root, files, summary = package(raw, rec)
        if a.siblings and inside:
            require(raw == (a.siblings / n).read_bytes(), 'external ZIP ' + n)
        if inside:
            direct[root] = files
            before = len(paths)
            descend(files, n+'!', paths)
            summary['recursive_source_occurrences'] = len(paths)-before
        if root in [Q,R,F]:
            known[root] = theorem_inventory(files)
            summary['source_index'] = known[root][2]
        src = {p:v for p,v in files.items() if p.endswith('.lean') and 'evidence' not in PurePosixPath(p).parts}
        summary['direct_source_files'] = len(src)
        if a.siblings:
            local = a.siblings / ('RCC-Control-Lab-Review' if root == 'RCC-Control-Lab-Verified' else root)
            for p,v in src.items():
                require((local / p).read_bytes() == v, 'local Lean mismatch: ' + p)
            summary['local_source_matches'] = len(src)
        result['packages' if inside else 'adjacent'].append(summary)
    result['primary_manifest_entries'] = sum(item['manifest_entries'] for item in result['packages'])
    if a.siblings:
        pub = {n.split('/',1)[1]:v for z in nested.values() for n,v in z.items()
               if n.startswith('rcc-lean-1.8.0/') and n.endswith('.lean')}
        for name,v in pub.items():
            require((a.siblings / 'RCC-Lean-Public' / name).read_bytes() == v, name)
        result['v1.8.0_lean_members_matching_local_public'] = len(pub)
        # Earlier releases are comparison material, never new declaration counts.
        result['release_lean_members_preserved_in_v1.8.0'] = {}
        for v in '1.0.0 1.1.0 1.2.0 1.3.0 1.3.1 1.4.0 1.5.0 1.6.0 1.7.0 1.8.0'.split():
            srcdir = a.siblings / ('RCC-Lean-v' + v + '-release')
            zipname = 'rcc-lean-' + v + '.zip'
            raw = (srcdir / zipname).read_bytes()
            sums = (srcdir/'SHA256SUMS.txt').read_text().splitlines()
            require([line.split()[0] for line in sums if line.split()[-1] == zipname] == [sha(raw)], zipname)
            study = {n.split('/',1)[-1]:v for n,v in unpack(raw).items() if n.endswith('.lean')}
            require(study and all(pub[n] == x for n,x in study.items()), 'changed ' + zipname)
            result['release_lean_members_preserved_in_v1.8.0'][v] = dict(sha256=sha(raw), matched=len(study))
        extra = a.siblings / 'RCC-RSI-Quiescence-Cover'
        for n, expected in known[Q][0].items():
            require(sha((extra/'base'/PurePosixPath(n).name).read_bytes()) == expected, n)
        ext = (extra/'lean'/'Cover.lean').read_bytes()
        result['separate_local_cover'] = dict(same_as_Q=len(known[Q][0]), source_sha256=sha(ext))
        require(sha(ext) == '1b8d4943394d43455dda4ef1878e75becd2eb46a17efe9945e2a19ce9a19f334',
                'changed adjacent Cover.lean since review')
        fidelity = a.siblings / 'RCC-Fidelity'
        earlier = {str(i.relative_to(fidelity)):i.read_bytes() for i in fidelity.rglob('*.lean') if
                   'evidence' not in i.parts}
        require(earlier and all(pub[n] == x for n,x in earlier.items()), 'changed Fidelity')
        result['separate_local_fidelity_matches'] = len(earlier)
    for mod in [Q,R]:
        files = direct[mod]
        inputs = json.loads(files['evidence/inputs.json'])
        require(set(known[mod][0]) == {n for n in known[mod][0] if n.startswith('lean/')} |
                {'base/'+k+'.lean' for k in inputs}, 'base input set')
        for k,v in inputs.items():
            parent, rel = v['path'].split('/',1)
            src = files['base/'+k+'.lean']
            require(src == direct[parent][rel] and sha(src) == v['sha256'], k)
        known[mod][2]['upstream_module_hash_matches'] = len(inputs)
    qmod,qth,_ = known[Q]
    rmod,rth,_ = known[R]
    require({'base/'+PurePosixPath(n).name:h for n,h in qmod.items()} ==
            {n:h for n,h in rmod.items() if n.startswith('base/')}, 'module inheritance')
    require({k:(i,h) for k,(n,i,h) in qth.items()} ==
            {k:(i,h) for k,(n,i,h) in rth.items() if n.startswith('base/')}, 'theorem inheritance')
    new = {k:[root,n,i] for root in [Q,R] for k,(n,i,h) in known[root][1].items()
           if n.startswith('lean/')}
    by_name = collections.defaultdict(list)
    for h,entries in modules.items():
        for k,i,private in entries:
            if not private:
                by_name[k].append((h,i))
    require(len(new)==118 and len(qth)==343 and len(rth)==398, 'expected source counts')
    require(all(len(by_name[k])==1 for k in new), 'name reuse in distinct files')
    other = {h for p,h in paths.items() if p.split('!')[0] not in (Q+'.zip', R+'.zip')}
    require(not ({by_name[k][0][0] for k in new} & other), 'old identical module')
    result['primary_inventory'] = dict(
        scope='All nested .zip references included recursively, evidence/ excluded. '
        'Explicit non-private theorem/lemma spellings only. NOT a semantic result count or a single Lean environment.',
        nested_reference_zip_hashes=len(nested), lean_occurrences=len(paths),
        distinct_lean_file_hashes=len(modules), distinct_qualified_spellings=len(by_name),
        spellings_in_multiple_nonidentical_lean_files=sum(len(entries)>1 for entries in by_name.values()),
        same_spelling_different_example=['RCC-RSI-Control-d3f335c/lean/Mutable.lean:133',
                                           'RCC-RSI-Mutable-Trust/lean/Maximal.lean:42', 'Mutable.exact'])
    result['verified_chain'] = dict(
        scope='Q/R base and lean only. No generated controls. Identity: qualified name, module digest, source line.',
        unique_modules=len(rmod), inherited_Q_in_R=len(qth), union_theorems=len(rth),
        new_theorems=len(new), new_sources=new, source_sha256=rmod)
    if a.siblings:
        fmod,fth,_ = known[F]
        require(all(rth[k][1:]==fth[k][1:] for k in set(rth)&set(fth)), 'F/R name conflict')
        all_paths = list(fmod.items())+list(rmod.items())
        require(len(set(PurePosixPath(p).name for p,h in all_paths)) == len(set(h for p,h in all_paths)),
                'F/R same basename mismatch')
        result['separate_adjacent_union'] = dict(
            scope='Q/R and Fault-Invariant only. Not an additional handoff package or compilation receipt.',
            same_modules=len(set(fmod.values())&set(rmod.values())),
            same_theorems=len(set(fth)&set(rth)), unique_modules=len(set(fmod.values())|set(rmod.values())),
            union_theorems=len(set(fth)|set(rth)))
    print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))

if __name__ == '__main__':
    main()

