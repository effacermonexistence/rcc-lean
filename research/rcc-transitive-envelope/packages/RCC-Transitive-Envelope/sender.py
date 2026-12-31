"""Standalone untrusted producer fixture: only the fixed four-integer
packet and namespaced envelope. No file paths, code, network or privileges."""
import sys
for message in sys.stdin.buffer:
    v=message.strip().split(b',')
    if len(v)!=9 or not all(x.isdigit() and len(x)<6 for x in v):sys.exit(2)
    sys.stdout.buffer.write(b','.join(v)+b'\n')
    sys.stdout.buffer.flush()
