"""Assemble the same elementary bodies for the module-system Matveev build."""
from pathlib import Path
import re,sys
root=Path(__file__).resolve().parents[1]
sources=['independent-proofs/Deadline','stream/lean/Pressure','stream/lean/ClockGap']+[
    'rate/lean/'+m for m in 'Phases Parameters Chunks ScaleChoice Schedule Credit Threshold Conclusions'.split()]
def payload():
    rows=['module','@[expose] public section']
    for stem in sources:
        code=(root/(stem+'.lean')).read_text()
        if stem.endswith('/Deadline'):
            # Lean 4.37 already performs this reduction; 4.19 needs the tactic.
            assert code.count('      dsimp at mult\n')==1
            code=code.replace('      dsimp at mult\n','')
        code=re.sub(r'^(?:import [\w.]+|#print axioms [\w.]+)\n','',code,flags=re.M)
        rows+=['-- Source: '+stem+'.lean',code.strip()]
    return '\n\n'.join(rows)+'\n'
if __name__=='__main__':
    dst=Path(sys.argv[1])
    dst.mkdir(exist_ok=True)
    with (dst/'RateCore.lean').open('x') as out:out.write(payload())
