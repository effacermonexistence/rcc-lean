from itertools import product
def masks(n,t):
 return [q for q in range(1<<n) if q.bit_count()<=t]
count=0
for n,a,b,h in product(range(9),range(4),range(4),range(4)):
 full=(1<<n)-1
 good=set()
 bad=set()
 shared=False
 for x in masks(n,h):
  # Enumerate every possible delivered panel directly.
  p={z for z in range(1<<n) if ((full^z)&~x).bit_count()<=a}
  q={z for z in range(1<<n) if (z&~x).bit_count()<=b}
  shared |= bool(p&q)
  good.update(p)
  bad.update(q)
 assert shared==(n<=a+b+h)
 assert bool(good&bad)==(n<=a+b+2*h)
 count+=1
print(count,'settings,',2*count,'comparisons, no differences')
