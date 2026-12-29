"""Synthetic model-boundary tests and independent witness falsification.

Usage: python3 -B adversarial.py /path/to/control-lab [--dump NEW_DIRECTORY]
"""
import argparse
from copy import deepcopy
import hashlib
from itertools import product
import json
from pathlib import Path
import subprocess

from audit import RUNNER, model, send
from reference import Reference, require


def fixtures():
    def unary(name, labels, rules, *, init=None, bad=(), acts='lr', cmd='c'):
        def transitions(x,c,a):
            return [[y, 'u', True] for y in rules.get(x+a, '')]
        return model(name, dict(zip('ABCD', labels)), [cmd], list(acts),
                     transitions, init, bad)
    # AB -> {B,D} loses. The subsequent losing singleton C supersedes the AB block.
    yield unary('orphan', 'abca', {'Al':'A','Ar':'D','Br':'B'},
                init=list('ABC'), bad='D'), (None, None)
    # First signal disambiguates *next* states despite choosing the same action.
    yield unary('same-action-private-history', 'aba',
                {'Al':'A','Bl':'C','Cr':'C'}, init=list('AB')), (1,2)
    yield unary('private-history-erased', 'aaa',
                {'Al':'A','Bl':'C','Cr':'C'}, init=list('AB')), (1,None)
    for label, key, public, blind, price in [
        ('public-free', 'ab', True, False, 1), ('public-merged', 'ab', False, False, 2),
        ('public-only', 'aa', True, True, 1), ('public-blind', 'aa', False, True, None)]:
        # Safe actions depend on the CURRENT state. Public labels arrive afterwards.
        def observed(x,c,a):
            return [[y, y if public else 'u', x == a] for y in 'AB']
        yield model(label, dict(zip('AB',key)), ['c'], list('AB'),
                    observed, ['A']), (1,price)
        if blind and public:
            yield model('public-too-late', dict(zip('AB',key)), ['c'], list('AB'),
                        observed), (None,None)
    # Sender observes command; a single encoder blind to the command would need k=3.
    def adapted(x,c,a):
        return [[x, 'u', (x == c) == (a == 'l')]]
    yield model('command-dependent', {x:x for x in 'ABC'}, list('AB'), list('lr'),
                adapted), (2,2)
    yield unary('fixed-common-action', 'ab', {'Al':'A','Bl':'B'}), (1,1)
    # A bare stop token has no progress semantics. Here D=1 is a rejection
    # of any still-live successor under stop.
    for contracted in [False, True]:
        yield model('stop-stutter-' + str(contracted), {'on':'s'}, ['stop'], ['wait'],
                    lambda *_: [['on', 'busy', not contracted]]), ((None,None) if contracted else (1,1))
        yield model('restart-' + str(contracted), {'off':'s', 'on':'s'}, ['stop'], ['tick'],
                    lambda x,*_: [['on' if x == 'off' else 'off','u',not contracted or x != 'off']],
                    ['off']), ((None,None) if contracted else (1,1))
        yield model('shared-verifier-fault-' + str(contracted), {'A':'s','B':'s'}, ['commit'], ['install'],
                    lambda *_: [['A','pass/pass',True]] + ([['B','pass/pass',True]] if contracted else []),
                    ['A'], ['B']), ((None,None) if contracted else (1,1))
        # As-designed, the replacement observes/uses the synthesized command law.
        # In the altered plant the replacement ignores both requested actions.
        yield model('controller-overwrite-' + str(contracted), {'A':'s','B':'s'}, ['tick'], ['l','r'],
                    lambda x,c,a: [['B','u', x=='A' or (not contracted and a=='l')]],
                    ['A']), ((1,None) if contracted else (1,1))
    # Same fixed policy, two individually safe edge additions with no shared
    # inductive invariant for the union.
    for u, v in product([0,1], repeat=2):
        def chain(x, *_):
            return ([[x, 'u', True]] + ([['B','u',True]] if x=='A' and u else [])
                    + ([['A','u',False]] if x=='B' and v else []))
        yield model(f'edge-union-{u}{v}', {'A':'s','B':'s'}, ['run'], ['go'], chain, ['A']), (
            (1,None) if u and v else (1,1))
    # If existential controllers may differ, even one state suffices.
    for u, v in product([0,1], repeat=2):
        def conflicts(x,c,a):
            return [['A','ok',True]] + ([['A','fault',False]] if (u if a=='l' else v) else [])
        yield model(f'policy-conflict-{u}{v}', {'A':'s'}, ['run'], ['l','r'], conflicts), (
            (None,None) if u and v else (1,1))
    for actions in [['refuse','improve'],['improve','refuse']]:
        yield model('no-liveness-' + actions[0], {'A':'s'}, ['run'], actions,
                    lambda *_: [['A','u',True]]), (1,1)
    # Same label and successor with opposite permission bits: 'ok' must
    # conservatively mean ALL copies for that tuple are allowed.
    yield model('mixed-flags', {'A':'s'}, ['run'], ['tick'], lambda *_:
                [['A','u',True],['A','u',False]]), (None,None)


def mutation_tests(instances):
    def mutate(name, path, replacement):
        model_in, original = instances[name]
        damaged = deepcopy(original)
        target = damaged
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = replacement
        try:
            Reference(model_in).check(damaged)
        except (KeyError, ValueError, IndexError) as ex:
            return dict(model=name, field=path, rejected=True, why=type(ex).__name__)
        raise RuntimeError(f'mutated witness survived: {name} {path}')
    history = 'same-action-private-history'
    return [
        mutate(history, ['policy',0,'signals',0,'sensor'], ['a','b']),
        mutate(history, ['policy',0,'signals',0,'i'], 4),
        mutate(history, ['policy',0,'signals',0,'action'], 'r'),
        mutate(history, ['policy',0,'signals',0,'next',0,'id'], 7),
        mutate(history, ['policy',0,'signals',0,'next'], []),
        mutate(history, ['policy'], []),
        mutate(history, ['lower','nodes',0,'rank'], 1),
        mutate(history, ['lower','nodes',0,'blocks',0,'rejected',0,'next'], 3),
        mutate(history, ['lower','nodes',0,'blocks',0,'rejected'], []),
        mutate(history, ['lower','nodes',0,'blocks'], []),
        mutate('mixed-flags', ['lower','nodes',0,'blocks',0,'rejected',0,'failure'], 'blocked'),
        mutate('shared-verifier-fault-True', ['lower','nodes',1,'unsafe'], []),
        mutate('command-dependent', ['lower','k'], 2),
        mutate('command-dependent', ['bits'], 0),
    ]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source', type=Path)
    ap.add_argument('--dump', type=Path, help='create a new directory of synthetic models and JS results')
    args = ap.parse_args()
    if args.dump:
        args.dump.mkdir()
    engine = args.source.resolve() / 'engine.js'
    tests = list(fixtures())
    result = {'engine_sha256':hashlib.sha256(engine.read_bytes()).hexdigest()}
    with subprocess.Popen(['node', '-e', RUNNER, str(engine)], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        replies = send(proc, [m for m, _ in tests])
        proc.stdin.close()
        require(proc.wait() == 0, 'JS execution error')
    instances = {}
    summary = {}
    for (m, expected), reply in zip(tests, replies):
        name = m['name']
        ref = Reference(m)
        r = reply['r']
        instances[name] = (m, r)
        residue = ref.check(r)
        require((r['firstK'], r['minK']) == expected, 'unexpected verdict ' + name)
        summary[name] = dict(**ref.verdict(), unreachable_proof_nodes=residue)
        if r['policy']:
            summary[name]['first_actions'] = [s['action'] for s in r['policy'][0]['signals']]
        if args.dump:
            for suff, payload in [('',m),('.result',r)]:
                (args.dump/(name+suff+'.json')).write_text(json.dumps(payload,indent=2)+'\n')
    require(summary['same-action-private-history']['first_actions'] == ['l','l'], 'encoder history')
    require(summary['no-liveness-refuse']['first_actions'] == ['refuse'], 'refusal first')
    require(summary['no-liveness-improve']['first_actions'] == ['improve'], 'improvement first')
    result['verified_models'] = len(tests)
    result['cases'] = summary
    result['rejected_mutants'] = mutation_tests(instances)
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
