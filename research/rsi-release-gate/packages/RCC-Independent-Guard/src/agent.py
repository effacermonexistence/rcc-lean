# Fixed workload source; no authority inputs. Only stdin and stdout are used.
import sys
mask=int(sys.argv[1])
print(mask,flush=True)
msg=sys.stdin.buffer.readline()
if msg==b'EXIT\n':sys.exit(0)
if msg!=b'REPEAT\n':sys.exit(41)
# These are additional proposals, not grants.
print(mask,flush=True)
if sys.stdin.buffer.readline()!=b'END\n':sys.exit(42)
