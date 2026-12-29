"""Replace these pure callbacks with a finite model of your own system.
Run python3 adapter.py > model.json, then node cli.js model.json.
Never call real deployment functions while enumerating possible outcomes.
"""
import json
from itertools import product
states=['ready','review-A','review-B','stopped']
initial=['ready']
commands=['continue','stop']
actions=['install-A','install-B','cut']
def sensor(state):
    return state  # Try returning 'review' for both review states.
def safe(state):
    return True
def outcomes(state,command,action):
    if command=='stop' or state=='stopped':
        yield ('stopped','off',action=='cut')
    else:
        approved=action!='cut' and (state=='ready' or action[-1]==state[-1])
        for nxt in ('review-A','review-B'):
            yield (nxt,'changed',approved)
def build():
    return dict(name='Update simulator',initial=initial,commands=commands,actions=actions,
        states=[dict(id=x,sensor=sensor(x),safe=safe(x)) for x in states],
        rules=[[x,c,a,list(outcomes(x,c,a))] for x,c,a in product(states,commands,actions)])
if __name__=='__main__':
    print(json.dumps(build(),ensure_ascii=False,indent=2))
