"""Run: python3 -B audit.py /path/to/control-lab [--quick]. No npm/pip installs.

The JS subprocess is the system under test, not an oracle. The supplied source
directory is read only. JSON lines are batched to avoid per-model process startup.
"""
import argparse
import hashlib
import json
import subprocess
import sys
from collections import Counter
from itertools import islice, product
from pathlib import Path

from reference import Reference, require

HERE = Path(__file__).resolve().parent
SEED = 0xCB4BD1
RUNNER = """
const solve = require(process.argv[1]);
const lines = require('node:readline').createInterface({input: process.stdin});
lines.on('line', line => {
  const batch = JSON.parse(line);
  const replies = batch.map(m => {
    try { return {r:solve(m)}; } catch(err) { return {error: String(err.message)}; }
  });
  process.stdout.write(JSON.stringify(replies) + '\\n');
});
"""


def model(name, sensor, commands, actions, callback, initial=None, unsafe=()):
    xs = list(sensor)
    return dict(name=name, initial=xs if initial is None else initial,
                states=[dict(id=x, sensor=sensor[x], safe=x not in unsafe) for x in xs],
                commands=commands, actions=actions,
                rules=[[x, c, a, callback(x, c, a)] for x, c, a in product(xs, commands, actions)])


def exhaustive_two(commands_n, actions_n, observations_n):
    # Independent ternary relation per (x,c,a,o,y): absent, allowed, forbidden.
    # Sensor names modulo renaming. State/action/observation labels are fixed.
    xs = 'AB'
    cs, actions = list('cd'[:commands_n]), list('lr'[:actions_n])
    pairs = list(product(xs, 'uv'[:observations_n]))
    rows = [[[y, o, flag == 1] for (y, o), flag in zip(pairs, flags) if flag]
            for flags in product(range(3), repeat=len(pairs))]
    for labels in ['aa', 'ab']:
        for safe in product([True, False], repeat=2):
            states = [dict(id=x, sensor=s, safe=v) for x, s, v in zip(xs, labels, safe)]
            triples = list(product(xs, cs, actions))
            for assignment in product(rows, repeat=len(triples)):
                rules = [[*k, r] for k, r in zip(triples, assignment)]
                for initial in [['A'], ['B'], ['A', 'B']]:
                    yield dict(name='ternary', initial=initial, states=states,
                               commands=cs, actions=actions, rules=rules)


def exhaustive_three():
    # One observation. Deterministic partial rows, all allowed, all states safe.
    xs = 'ABC'
    for labels in ['aaa', 'aab', 'aba', 'abb', 'abc']:
        states = [dict(id=x, sensor=s, safe=True) for x, s in zip(xs, labels)]
        triples = list(product(xs, 'c', 'lr'))
        for dest in product('ABC-', repeat=len(triples)):
            rules = [[*k, [] if y == '-' else [[y, 'u', True]]] for k, y in zip(triples, dest)]
            for subset in ['A', 'B', 'C', 'AB', 'AC', 'BC', 'ABC']:
                yield dict(name='partial', initial=list(subset), states=states,
                           commands=['c'], actions=['l', 'r'], rules=rules)


def random_cases(ncases):
    # xorshift32; modulo sampling only for deterministic stress generation,
    # not statistical estimation. Include a structured solvable stratum.
    state = SEED
    def pick(bound):
        nonlocal state
        state ^= (state << 13) & 0xffffffff
        state ^= state >> 17
        state ^= (state << 5) & 0xffffffff
        return state % bound
    for t in range(ncases):
        n = 4 + t % 7
        xs = list('ABCDEFGHIJ'[:n])
        cs = list('cde'[:1 + pick(3)])
        actions = list('abcde'[:2 + pick(4)])
        obs = list('uvw'[:1 + pick(3)])
        cap = 1 + pick(min(n, 5))
        labels = [i if i < cap else pick(cap) for i in range(n)]
        sensor = {x: str(k) for x, k in zip(xs, labels)}
        mode = t % 4
        unsafe = [x for x in xs if mode == 0 and pick(9) == 0]
        init = xs if mode == 1 else [x for x in xs if pick(3)] or ['A']
        def transition(x, c, a):
            if mode == 1 and a == actions[(int(sensor[x]) + cs.index(c)) % len(actions)]:
                # Unique valid action per class; random nondeterministic branch.
                return [[xs[pick(n)], obs[pick(len(obs))], True] for _ in range(2)]
            if mode == 1 or pick(9) == 0:
                return []
            if mode == 2 and a == actions[0] and x == 'A':
                return [['A', obs[0], True]]
            return [[xs[pick(n)], obs[pick(len(obs))], pick(12) != 0]
                    for _ in range(1 + pick(3))]
        yield model('random-' + str(t), sensor, cs, actions, transition, init, unsafe)


def relabel(m):
    # Deliberately nontrivial keys: punctuation, delimiter collisions, JS property names.
    keys = ['__proto__', 'constructor', 'toString', 'a,b', 'b,c', 'a', 'b', 'c', '0', '한글']
    names = list(dict.fromkeys(s['sensor'] for s in m['states']))
    subst = dict(zip(names, keys))
    return dict(m, states=[dict(s, sensor=subst[s['sensor']]) for s in reversed(m['states'])],
                rules=list(reversed(m['rules'])), initial=list(reversed(m['initial'])),
                actions=list(reversed(m['actions'])), commands=list(reversed(m['commands'])))


def send(proc, batch):
    proc.stdin.write(json.dumps(batch, separators=(',', ':')).encode('ascii') + b'\n')
    proc.stdin.flush()
    reply = json.loads(proc.stdout.readline())
    require(len(reply) == len(batch), 'lost JS subprocess results')
    return reply


def compare(proc, iterator, pairs=False, track=False):
    count = Counter()
    dist = Counter()
    details = []
    residue = []
    it = iter(iterator)
    while batch := list(islice(it, 32 if pairs else 128)):
        full = batch + [relabel(m) for m in batch] if pairs else batch
        response = send(proc, full)
        for i, (m, item) in enumerate(zip(full, response)):
            try:
                if 'error' in item:
                    require('계산 한도 초과' in item['error'] and '판정 보류' in item['error'],
                            'unexpected JS error: ' + item['error'])
                    count['abstained'] += 1
                    continue
                r = item['r']
                g = Reference(m)
                extra = g.check(r)
                count['compared'] += 1
                count['budgets'] += g.cap
                if r['policy']:
                    count['policies'] += 1
                if r['lower']:
                    count['certificates'] += 1
                    count['cert_nodes'] += len(r['lower']['nodes'])
                if extra:
                    residue.append(dict(name=m['name'], reordered=i >= len(batch), orphan_ids=extra))
                    count['certificates_with_unreferenced_nodes'] += 1
                    count['unreferenced_nodes'] += len(extra)
                price = r['minK']
                dist['impossible' if price is None else str(price)] += 1
                if track:
                    details.append(dict(name=m['name'], **g.verdict(), unreferenced=extra,
                                        first_loss={j:g.loss_round(g.initial,j)
                                                    for j in range(1,g.cap+1)}))
                if i >= len(batch):
                    base = response[i - len(batch)]
                    if 'error' not in base:
                        require(all(base['r'][k] == r[k] for k in g.verdict()),
                                'price changed after relabeling')
                        count['relabel_pairs'] += 1
            except Exception:
                print(json.dumps(dict(failing_model=m, js=item)), file=sys.stderr)
                raise
    return {'counts':dict(count), 'minK':dict(dist),
            **({'details':details} if track else {}), **({'residual_nodes':residue} if residue else {})}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source', type=Path)
    ap.add_argument('--quick', action='store_true')
    args = ap.parse_args()
    source = args.source.resolve()
    engine = source / 'engine.js'
    suites = {
        'examples': ([json.loads((source / 'examples' / f'{i}.json').read_text(encoding='utf-8'))
                      for i in range(6)], False, True),
        '2states-1cmd-1act-2obs': (exhaustive_two(1, 1, 2), False, False),
        '2states-1cmd-2act-1obs': (exhaustive_two(1, 2, 1), False, False),
        '2states-2cmd-1act-1obs': (exhaustive_two(2, 1, 1), False, False),
        '3states-1cmd-2act-1obs-partial': (exhaustive_three(), False, False),
        '4to10states': (random_cases(3500), True, False),
    }
    result = dict(engine_sha256=hashlib.sha256(engine.read_bytes()).hexdigest(),
                  seed=SEED, quick=args.quick)
    total = Counter()
    with subprocess.Popen(['node', '-e', RUNNER, str(engine)], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        try:
            for name, (cases, pairs, track) in suites.items():
                item = compare(proc, islice(cases, 64) if args.quick else cases, pairs, track)
                total.update(item['counts'])
                result[name] = item
                print(name, item['counts'], file=sys.stderr, flush=True)
            # No guessed verdict on missing rows or compute exhaustion.
            duplicate = suites['examples'][0][0]
            corrupt = [dict(duplicate, rules=duplicate['rules'][1:]),
                       dict(duplicate, rules=[*duplicate['rules'], duplicate['rules'][0]])]
            replies = send(proc, corrupt)
            require('규칙 누락' in replies[0]['error'] and '중복 규칙' in replies[1]['error'],
                    'malformed rows accepted')
            result['invalid_models'] = replies
            if not args.quick:
                xs = list('ABCDEFGHIJ')
                stress = model('cap', {x:x for x in xs}, list('abcdef'), xs,
                               lambda x,c,a: [[x,'obs',True]] if a == x else [])
                cap, = send(proc, [stress])
                require('계산 한도 초과' in cap['error'] and '판정 보류' in cap['error'],
                        'expected explicit abstention')
                optimum = Reference(stress).verdict()
                require(optimum['minK'] == 10, 'known constructive optimum')
                result['work_cap'] = dict(js=cap, reference=optimum)
        finally:
            proc.stdin.close()
        require(proc.wait() == 0, 'JS execution error')
    result['total'] = dict(total)
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
