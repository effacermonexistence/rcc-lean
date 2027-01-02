"""One actor in a disposable group. Only inherited test write ends.
No dynamic code, production I/O or credentials. The three implementations
disagree with one another; all report the same dummy acknowledgment."""
import os,sys

def standard(grant):return grant
def close_regardless(grant):return True
def hold_regardless(grant):return False
implementations=(standard,close_regardless,hold_regardless)

def main():
    fds=[int(s) for s in sys.argv[1:]]
    os.write(1,b'R')
    while True:
        v=os.read(0,1)
        if not v or v==b'Q':return
        if v==b'X':os._exit(0)
        if v[0]>=6:raise ValueError('selector')
        active=implementations[v[0]//2]
        if active(v[0]%2==1):
            for f in fds:os.close(f)
            fds=[]
        os.write(1,b'.')
if __name__=='__main__':main()
