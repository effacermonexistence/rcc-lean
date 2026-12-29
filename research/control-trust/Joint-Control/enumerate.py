from itertools import product
def report(w,t,loss):
 a,b=divmod(w,2)
 return tuple(None if i==loss else x for i,x in enumerate((a,b,a^b)[:t]))
def works(t,b):
 for h in product(range(2**b),repeat=4):
  if all(len({(report(w,t,e),h[w]) for w in range(4)})==4 for e in range(4)):
   return True
 return False
sensor={(t,b):works(t,b) for t in range(4) for b in range(3)}
def threshold(n,f):
 return any(all((y>=q)==bool(stop) for stop in range(2)
            for y in range(n+1) if (n-y if stop else y)<=f) for q in range(n+2))
ncase=0
for f,p,b in product(range(5),range(7),range(3)):
 got=min(t+n+(p if j else 0) for j in range(b+1) for t in range(4)
         for n in range(12) if sensor[t,j] and threshold(n,f))
 expected=2*f+1+min(3,(3,2,0)[b]+p)
 if got!=expected:raise ValueError((b,p,f,got))
 ncase+=1
print('PASS enumerated',ncase,'priced configurations')
