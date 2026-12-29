import sys
from pathlib import Path
from replay_originals import replay
if __name__=='__main__':
    assert sys.argv[1]=='--lean'
    replay(Path(sys.argv[2]).resolve())
