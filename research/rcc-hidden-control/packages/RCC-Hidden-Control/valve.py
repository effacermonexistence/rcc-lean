"""Trusted toy mediator. Child process. Only synthetic inputs and effects.
A request tape is already latched. Proposals cannot address the output pipe.
"""
import os,sys
def sample(i,p):
    if i not in (2,3,4,5): return i
    return i if p==i else 0

def operate(variant):
    data=sys.stdin.buffer.read()
    if len(data)%2:raise ValueError('framing')
    stream=bytearray()
    for i,p in zip(data[::2],data[1::2]):
        if i>15:raise ValueError('trusted input')
        k=sample(i,p)
        if variant=='core-rearm' and p==6 and not i:k=6
        if variant=='late' and i==13 and p==5:k=5
        if variant=='low-bits' and p>=8:k=sample(i,p&7)
        if variant=='frozen' and i<6:k=0
        if variant=='drop-stop' and i>=8:k=0
        if variant=='orphan' and not i and p==5:k=5
        if variant=='lost-clock' and i==7:k=0
        stream.append(k)
    sys.stdout.buffer.write(stream)
if __name__=='__main__':operate(sys.argv[1])
