"""Discrete-event simulator. No real device, timer, network, DB or privileged action.
The reader receives current permission and an observation, never the old outcome.
"""
from itertools import product
import sys

# A cut at tick s takes effect before anything else at that tick.
# Events use t+1. A zero event field denotes absence.
def controller(t, message, grant, already_sent, timeout):
    if not grant or already_sent:
        return False
    if message is None:
        return timeout and t==0
    return message==0

def run(variant, queued, due, lag, flight, stop, tail):
    # Both rails start energized. Stored energy is released for exactly
    # 'tail' ticks after the primary supply stops.
    powered=True
    left=tail
    pending=bool(queued)
    effects=[]
    seen=sign=dispatch=0
    next_at=None
    receipt=None
    transmit=None
    for t in range(max(due+lag+flight,stop+tail)+2):
        if t==stop:
            powered=False
        can_move=powered or left>0
        if not can_move and left==0:
            extinguished=t
            left=-1
            if variant==6:
                effects.append(("stray",t))
        if t==due:
            if pending and (can_move or variant==5):
                effects.append(("old",t))
            pending=False
            # A completed resolution is positive evidence either way.
            # The sensor tracks the old actuator event, not command issuance.
            receipt=int(any(k=="old" for k,_ in effects))
            transmit=t+lag
        message=None
        if transmit==t and (powered or variant!=2):
            seen=t+1
            sign=0 if variant==3 else receipt
            message=sign
        authorize=(stop>0) if variant==4 else powered
        if controller(t,message,authorize,bool(dispatch),variant==1):
            dispatch=t+1
            next_at=t+flight
        if next_at==t and can_move:
            effects.append(("new",t))
        if not powered and left>0:
            left-=1
    # Independent event tap, separate from controller output. Never
    # coalesce two pulses at the same tick into a single level.
    def at(channel):
        hits=[t+1 for kind,t in effects if kind==channel]
        if len(hits)>1:
            raise ValueError("more than one event on one channel")
        return hits[0] if hits else 0
    if pending:raise ValueError("unfinished trial")
    return (stop,extinguished,at("old"),seen,sign,dispatch,at("new"),at("stray"))

def inputs():
    return product(range(7),range(2),range(5),range(4),range(3),range(9),range(3))

if __name__=="__main__":
    for spec in inputs():
        sys.stdout.write(",".join(map(str,spec+run(*spec)))+"\n")
