"""Small finite static Code/Cover adapter and exhaustive finite cross-checks.

usage:
  python3 -B static.py SOURCE_DIR
  python3 -B static.py --emit < static-input.json | node SOURCE_DIR/cli.js

--emit input: {"sensor":["p","p"],"side":["L","R"],
               "actions":["l","r"],"allowed":[["l"],["r"]]}
Each state is its array index. An empty allowed list denotes no valid action.
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import hashlib
import json
import subprocess
import sys

from audit import RUNNER, model, send
from reference import Reference, partitions, require


def lift(sensor, side, actions, allowed):
    """One public command, one action per decoder function Z -> A, safe self-loops."""
    n = len(sensor)
    require(0 < n <= 10 and n == len(side) == len(allowed), 'invalid static dimensions')
    labels = list(dict.fromkeys(side))
    require(all(isinstance(s, str) and s.strip() and
                len(s.encode('utf-16-le')) <= 200 for s in sensor), 'invalid sensor label')
    require(all(isinstance(z, str) and z for z in side), 'invalid side-information label')
    require(isinstance(actions, (tuple,list)) and all(isinstance(a,str) and a for a in actions)
            and len(set(actions)) == len(actions) > 0, 'actions must be unique labels')
    require(all(isinstance(row, (tuple,list)) and set(row) <= set(actions)
                for row in allowed), 'invalid permission relation')
    require(len(actions) ** len(labels) <= 10, 'decoder menu exceeds v0.1 action limit')
    menus = list(product(actions, repeat=len(labels)))
    action_names = [str(i) for i in range(len(menus))]
    states = {str(i): s for i, s in enumerate(sensor)}
    def outcomes(x, c, a):
        i = int(x)
        actual = menus[int(a)][labels.index(side[i])]
        return [[x, 'same', actual in allowed[i]]]
    return model('static: action indexes Z-to-A menu', states, ['choose'], action_names, outcomes)


def code(s, z, A, R, k):
    # Literal Cartesian enumeration of every encoder and decoder.
    U, Z = list(dict.fromkeys(s)), list(dict.fromkeys(z))
    for e in product(range(k), repeat=len(U)):
        address = [Z.index(v)*k + e[U.index(u)] for u, v in zip(s,z)]
        for d in product(A, repeat=k*len(Z)):
            if all(d[j] in row for j, row in zip(address,R)):
                return True
    return False


def cover(s, z, A, R, k):
    # Which sensor fibres does each possible menu entry cover?
    U, Z = set(s), list(dict.fromkeys(z))
    covers = [{u for u in U if all(f[Z.index(v)] in row
                                  for t, v, row in zip(s,z,R) if t == u)}
              for f in product(A, repeat=len(Z))]
    return any(set().union(*choices) == U for choices in product(covers, repeat=k))


def universal(g):
    # Includes both singleton permissions and unrestricted permissions.
    labels = list(dict.fromkeys(g))
    for R in product(['0','1','01'], repeat=len(g)):
        if not any(all(d[labels.index(v)] in row for v, row in zip(g,R))
                   for d in product('01', repeat=len(labels))):
            return False
    return True


def symbols(n):
    for parts in partitions(n):
        yield [str(next(i for i, row in enumerate(parts) if x in row)) for x in range(n)]


def verify(proc):
    totals = Counter()
    for n in range(1, 4):
        for s, z in product(symbols(n), repeat=2):
            relations = list(product([[],['0'],['1'],['0','1']], repeat=n))
            batch = [lift(s,z,['0','1'],R) for R in relations]
            for game, R, reply in zip(batch, relations, send(proc, batch)):
                r = reply['r']
                Reference(game).check(r)
                totals['static_models'] += 1
                if r['minK'] is None:
                    totals['impossible'] += 1
                require(r['firstK'] == r['minK'] and r['firstBits'] == r['bits'],
                        'static/dynamic reduction prices')
                for k in range(5):
                    by_code = code(s,z,'01',R,k)
                    by_cover = cover(s,z,'01',R,k)
                    require(by_code == by_cover == (r['minK'] is not None and k >= r['minK']),
                            f'code vs cover vs lift {s,z,R,k}')
                    for width in range(3):
                        if k == 2**width:
                            require(by_code == (r['bits'] is not None and r['bits'] <= width),
                                    'static price')
                    totals['static_budgets'] += 1
        for k in range(1,5):
            success = []
            for g in product(range(k), repeat=n):
                yes = universal(g)
                require(yes == (len(set(g)) == n), 'universal iff injection')
                success.append(yes)
                totals['fixed_sensors'] += 1
            require(any(success) == (k>=n), 'universal alphabet threshold')
            if k in (1,2,4):
                require(any(success) == ((n-1).bit_length() <= k.bit_length()-1),
                        'universal price')
                totals['universal_widths'] += 1
    # A receiver-only criterion can be included in a static menu, but an
    # adaptive command changes the encoder. All three states have distinct
    # response vectors (1,0), (0,1), (0,0).
    s = list('ABC')
    adapted = [code(s,'uuu','01', [('1' if x == c else '0') for x in s],2) for c in 'AB']
    fixed = [code(list('AABBCC'), list('ababab'),'01',
                  ['1','0','0','1','0','0'], k) for k in (1,2,3)]
    require(all(adapted) and fixed == [False,False,True], 'shared vs command')
    return dict(**totals, adapted_2=adapted, fixed_1_2_3=fixed)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source', type=Path, nargs='?')
    ap.add_argument('--emit', action='store_true')
    args = ap.parse_args()
    if args.emit:
        print(json.dumps(lift(**json.load(sys.stdin))))
        return
    if args.source is None:
        ap.error('expected SOURCE_DIR or --emit')
    engine = args.source.resolve() / 'engine.js'
    with subprocess.Popen(['node','-e',RUNNER,str(engine)], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        try:
            summary = verify(proc)
        finally:
            proc.stdin.close()
        require(proc.wait() == 0, 'JS execution error')
    print(json.dumps(dict(engine_sha256=hashlib.sha256(engine.read_bytes()).hexdigest(),
                          **summary), indent=2))


if __name__ == '__main__':
    main()
