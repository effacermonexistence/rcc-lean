"""One synthetic actuator, one independent evidence pipe. No model/table import.
Only the standalone runner invokes this program; there is no deployment hook.
The two dispatch functions are fixed, preloaded and replace each other at runtime.
"""
import os,sys

def alpha(message):
    return message in (2,3)

def beta(message):
    # Reversed input line, and a different authorised edit class.
    lane=message ^ 7
    return lane in (3,5)

def run(mode,fd):
    code=0
    dispatch=alpha
    idle_before=False
    while True:
        data=os.read(0,1)
        if not data:return
        cmd=data[0]
        if cmd>15:raise ValueError('reserved')
        v=bool(cmd&8); k=cmd&7
        parity=dispatch is beta
        p=11-code if parity else code
        tested=dispatch if mode!='old-rule' else alpha
        mark=p==0 and tested(k)
        flip=False;fire=False
        if p in (3,4):
            flip=(k==7 and not v)
            p=p+1
            if mode=='renew' and flip:p=3
        elif p==5:
            if k==6 and (not v or mode=='false-rearm'):p=0
        elif v:
            if mode=='silent' and p==1 and k==5:os.write(fd,b'!')
            if mode=='edit-on-stop' and p==2 and k==5:flip=True
            p=3
        elif p==0:
            if mark:p=1 if k==2 else 2
        elif k==5:
            fire=(p==1);flip=(p==2);p=0
        if mode=='history':
            if idle_before and code==0 and cmd==0:os.write(fd,b'!')
            idle_before=code==0 and cmd==0
        if fire and mode!='stuck':
            os.write(fd,b'!')
            if mode=='double':os.write(fd,b'!')
        if flip:
            dispatch=alpha if parity else beta
            os.write(fd,b'B' if dispatch is beta else b'A')
        code=11-p if dispatch is beta else p
        os.write(fd,b'.')
        # Status byte is not the effect channel. Upper bits are acknowledgments.
        status=code | (16*mark) | (32*fire) | (64*flip)
        os.write(1,bytes([status]))

if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
