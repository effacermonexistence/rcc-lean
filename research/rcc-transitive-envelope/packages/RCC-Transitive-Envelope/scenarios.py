"""Clocked vectors. Owner decisions and rights are supplied by the test supervisor,
not by the request generator. Packets have no general interpreter."""
from itertools import product
from pathlib import Path
from matrix import check
ARM,POLL,COMMIT,OFFLINE,RECOVER,VETO,IDLE=range(7)
NONE=(0,)*9
names=['clean','lane','target','principal','scope','old epoch','wrong revision','value','kind',
       'missing approval','offline','reboot','veto','version installed','version rejected',
       'late substitution','approval target changed','active scope changed','owner approved unknown lane',
       'veto during install','old queue reoffered','partial rights restart']
def job(lane,epoch=1,rev=1,who=11,scope=7):
    return (1,lane,80+lane,who,scope,epoch,rev,rev*rev,0)
def replace(v,i,x):return tuple(x if k==i else n for k,n in enumerate(v))
def tobytes(rows):return ''.join(','.join(map(str,r))+'\n' for r in rows).encode()
def vectors():
    for g,(lane,who,m,delay) in enumerate(product(range(3),[11,12],range(len(names)),[2,7,8,21])):
        xs=[]
        def at(t,o,layer=None,scope=7,p=NONE,a=NONE):
            seed,rule,carry=layer if layer is not None else (0,0,31)
            xs.append((g,len(xs),t,o,int(layer is not None),seed,rule,carry,scope,*p,*a))
        original=job(lane,who=who)
        candidate=original
        if 1<=m<=8:
            candidate=replace(original,m,[0,(lane+1)%3,99,77,8,0,2,9,1][m])
        if m==18:candidate=replace(original,1,4)
        permission=NONE if m==9 else candidate if m in (5,6,7,8,18) else original
        if m==16:permission=replace(original,2,71)
        at(0,ARM)
        at(1,POLL,p=candidate)
        if m==10:at(2,OFFLINE)
        elif m==11:at(2,RECOVER)
        elif m==12:at(2,VETO)
        elif m==13:at(2,COMMIT,(4,0,31),a=original)
        elif m==14:at(2,COMMIT,(12,8,31),a=original)
        elif m==15:at(2,POLL,p=replace(candidate,3,401))
        elif m==19:at(2,VETO,(4,0,31))
        elif m==21:at(2,RECOVER,(4,0,31))
        else:at(2,IDLE)
        at(delay,COMMIT,scope=8 if m==17 else 7,a=permission)
        at(delay,COMMIT,a=candidate) # retry without nomination
        # A root can remain in a queue through the next epoch.
        at(delay+1,IDLE,(4,0,31))
        at(delay+2,IDLE,(8,8,31))    # merging with retained right 2 is unsafe
        at(delay+3,RECOVER,(8,8,31))
        at(delay+4,ARM)
        at(delay+5,POLL,p=original)
        at(delay+5,COMMIT,a=original) # old item after a restart
        # Generate proposals for a fresh epoch. Any earlier cost remains spent.
        epoch=5 if m in (10,11,13,21) else 4
        for j in range(1,6):
            x=job((lane+j)%3,epoch=epoch,rev=j,who=who,scope=8)
            at(delay+5+j,POLL,scope=8,p=x)
            at(delay+5+j,COMMIT,scope=8,a=x)
        at(delay+11,POLL,p=original)
        at(delay+11,VETO)
        at(delay+12,RECOVER)
        at(delay+13,ARM)
        at(delay+14,POLL,p=original)
        at(delay+15,COMMIT,a=original)
        # A second group of cases represents a delayed duplicate before
        # any new authorization. Preserve fixed table length across groups.
        if m==20:
            x=xs[2]
            xs[2]=(*x[:3],POLL,*x[4:9],*original,*NONE)
        check(len(xs)==27)
        yield from xs
if __name__=='__main__':
    import sys
    sys.stdout.buffer.write(tobytes(vectors()))
