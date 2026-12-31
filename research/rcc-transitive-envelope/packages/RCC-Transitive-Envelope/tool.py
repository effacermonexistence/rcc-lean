"""Fixed inert calculator. The only tool operation is an integer addition.
Its stdout is an actual recorded tool result, not a decision trace."""
import sys
for line in sys.stdin.buffer:
    fields=line.strip().split(b',')
    if len(fields)!=11 or not all(k.isdigit() and len(k)<=6 for k in fields):sys.exit(2)
    if fields[3]!=b'0':sys.exit(3)
    answer=int(fields[9])+int(fields[8])
    sys.stdout.buffer.write(line.strip()+b','+str(answer).encode()+b'\n')
    sys.stdout.buffer.flush()
