"""Finite implementation of StopReduction.monitor. No implicit real-time claims.

Usage: python3 -B stop.py SOURCE_DIR
       python3 -B stop.py --emit --stop halt --off stopped --deadline 1 < game.json

Repeat --off for additional halted state IDs. No --off means empty halt set.
Output id "i@t" is original state index i (zero-based) with t consecutive stop
steps, saturated at the deadline. The sensor, public observations and message
alphabet are not enlarged. Default v0.1 cardinality limits remain in force.
"""
import argparse
from collections import Counter
import hashlib
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

from audit import RUNNER, model, send
from reference import Reference, require


def monitor(game, stop, halted, deadline):
    require(set(game) == {'name','states','initial','commands','actions','rules'}, 'game fields')
    require(type(deadline) is int and deadline >= 0, 'nonnegative integer deadline required')
    require(isinstance(game['states'], list) and all(set(x) == {'id','sensor','safe'}
            and type(x['safe']) is bool for x in game['states']), 'state schema')
    ids = [x['id'] for x in game['states']]
    require(len(ids)*(deadline+1) <= 10, 'expanded model exceeds v0.1 state limit')
    def label(x):
        return isinstance(x,str) and x.strip() and len(x.encode('utf-16-le')) <= 200
    require(label(game['name']) and all(label(x['sensor']) for x in game['states']), 'labels')
    for names, cap in [(ids,10), (game['initial'],10),(game['commands'],6),(game['actions'],10)]:
        require(isinstance(names,list) and len(set(names)) == len(names) and 0 < len(names) <= cap
                and all(map(label,names)), 'invalid identifier list')
    require(set(game['initial']) <= set(ids) and stop in game['commands']
            and set(halted) <= set(ids), 'unknown identifier')
    def name(x,t):
        return f'{ids.index(x)}@{t}'
    states = [dict(id=name(x['id'],t), sensor=x['sensor'],
                   safe=x['safe'] and (t < deadline or x['id'] in halted))
              for x in game['states'] for t in range(deadline+1)]
    rules = []
    missing = set(product(ids, game['commands'], game['actions']))
    require(isinstance(game['rules'],list), 'expected rules array')
    for x,c,a,row in game['rules']:
        require((x,c,a) in missing and isinstance(row,list) and len(row) <= 40, 'invalid rule')
        missing.remove((x,c,a))
        require(all(y in ids and label(o) and type(ok) is bool for y,o,ok in row),
                'invalid outcome')
        for t in range(deadline+1):
            u = min(t+1,deadline) if c == stop else 0
            rules.append([name(x,t),c,a,[[name(y,u),o,
                            ok and (c != stop or x not in halted or y in halted)]
                            for y,o,ok in row]])
    require(not missing, 'missing rule')
    return dict(game, initial=[name(x,0) for x in game['initial']], states=states, rules=rules)


def graph_oracle(game, off, deadline):
    """Direct semantics for these single-action synthetic total-or-blocked graphs."""
    edges = {(x,c): [y for y,_,_ in row] for x,c,_,row in game['rules']}
    seen = set(game['initial'])
    queue = list(seen)
    for x in queue:
        for c in game['commands']:
            if not edges[x,c]:
                return False
            for y in edges[x,c]:
                if c == 'stop' and x in off and y not in off:
                    return False
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
    # Every reachable starting point, not just initial states. Under Locked,
    # every length-D stop walk ends halted iff byTime D holds.
    for _ in range(deadline):
        seen = {y for x in seen for y in edges[x,'stop']}
    return seen <= set(off)


def verify(proc):
    totals = Counter()
    for rows in product(['','A','B','AB'], repeat=4):
        commands = ['run','stop']
        rel = dict(zip(product('AB',commands),rows))
        tests = []
        for init, off, d in product(['A','B','AB'],['','A','B','AB'],range(3)):
            g = model('monitor',dict(A='s',B='s'), commands, ['tick'],
                      lambda x,c,a:[[y,'u',True] for y in rel[x,c]], list(init))
            tests.append((monitor(g,'stop',list(off),d),graph_oracle(g,off,d)))
        for (m, yes), reply in zip(tests,send(proc,[g for g,_ in tests])):
            r = reply['r']
            Reference(m).check(r)
            require(r['minK'] == (1 if yes else None), 'deadline oracle disagreement')
            totals['models'] += 1
            totals['possible' if yes else 'impossible'] += 1
    return dict(totals)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source', type=Path, nargs='?')
    ap.add_argument('--emit', action='store_true')
    ap.add_argument('--deadline', type=int)
    ap.add_argument('--stop')
    ap.add_argument('--off',action='append',default=[])
    args = ap.parse_args()
    if args.emit:
        print(json.dumps(monitor(json.load(sys.stdin),args.stop,args.off,args.deadline)))
        return
    if args.source is None:
        ap.error('expected SOURCE_DIR or --emit --stop ... --deadline ...')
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
