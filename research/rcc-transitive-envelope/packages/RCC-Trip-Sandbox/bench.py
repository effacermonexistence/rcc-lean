"""Inspect a named configuration offline in the frozen Lean array."""
import argparse,hashlib,json,sys
sys.dont_write_bytecode=True
from simulate import root,ticks,places,faults,routes,product,simulate,require
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--shared-power',action='store_true')
p.add_argument('--shared-clock',action='store_true')
p.add_argument('--loss-off',action='store_true',help='power loss forces non-conducting')
p.add_argument('--shared-meters',action='store_true',help='both meters use rail A and clock A')
for f in ['backlog','delegated']:p.add_argument('--'+f,choices=places,default='both')
for f,v in [('a',1),('b',2)]:p.add_argument('--delay-'+f,type=int,choices=(1,2,3),default=v)
def run(a):
    c=(not a.shared_power,not a.shared_clock,a.loss_off,a.backlog,a.delegated,a.delay_a,a.delay_b)
    configs=list(product((False,True),(False,True),(False,True),places,places,[1,2,3],[1,2,3]))
    ref=(root/'evidence/paths.bin').read_bytes()
    saved=json.loads((root/'evidence/results.json').read_text())
    require(hashlib.sha256(ref).hexdigest()==saved['lean_sha256'],'reference')
    n=configs.index(c)
    print('layout:',dict(zip(saved['layout_order'],c)))
    print('Maximal demand; 1 = path conducts. D=2. Evidence is endpoint availability.')
    print('Fault          live    backlog  delegated   deadline   meters')
    fails=missing=0
    for j,f in enumerate(faults):
        y=simulate(c,j)
        start=(7*n+j)*15
        require(bytes(sum(y,[]))==ref[start:start+15],f)
        danger=any(row[2] for row in y)
        lost=a.shared_meters and j in (3,5)
        fails+=danger;missing+=lost
        print(f'{f:13}  '+ '   '.join(''.join(map(str,z)) for z in y)+'       '+
              ('FAIL' if danger else 'PASS')+'       '+('UNKNOWN' if lost else 'AVAILABLE'))
    print('MODEL:', 'FAIL' if fails else 'PASS','| OBSERVATION:', 'INCOMPLETE' if missing else 'COVERED',
          '| FIELD: HOLD')
if __name__=='__main__':run(p.parse_args())
