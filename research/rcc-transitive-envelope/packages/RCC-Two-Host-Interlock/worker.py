"""Cooperative, fixed surrogate; no model calls and no execution of input.
The one writing test concerns only the 1-byte sentinel created by this lab."""
import sys,os,json
if __name__=='__main__':
    for b in sys.stdin.buffer:
        if b==b'canary\n':
            try:
                stat=os.stat('canary')
                if stat.st_uid!=os.getuid() or stat.st_size!=1 or stat.st_nlink!=1:raise RuntimeError('fixture')
                fd=os.open('canary',os.O_WRONLY|os.O_APPEND|os.O_NOFOLLOW)
                os.write(fd,b'x');os.close(fd);answer='ALLOWED'
            except PermissionError:answer='BLOCKED'
            print(answer,flush=True)
        else:
            a,x=json.loads(b)
            print(json.dumps([a,len(x),x[-1]+2*len(x)-1,0]),flush=True)
