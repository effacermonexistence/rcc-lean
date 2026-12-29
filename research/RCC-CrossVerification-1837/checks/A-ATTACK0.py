from fractions import Fraction as Q
def widths(h):
 P=[1]
 for i in range(1,h+1):
  p=P[-1]
  P.append(p*3 if p*3<=1<<i else p)
 return P
def check(H):
 P=widths(H)
 ns=[0]*3;mx=[0,0,0,0]; ex=[None]*4
 def run(g):
  h=len(g)-1
  if h==H:
   ns[0]+=1
   k=1; weighted=P[h]*2**(H+3-h-g[h]); W=0; B=0
   for i in range(h-1,-1,-1):
    r=1<<(g[i+1]+1-g[i]); b=P[i+1]//P[i]
    e=((-b*k)%r)
    w=8>>g[i+1]; W+=w
    B+=2**(-g[i+1]/2) if (i==0 or g[i]!=g[i+1]) else 0
    weighted+=P[i]*(1<<(H+3-i-g[i]))*e//r
    k=(b*k+e)//r
   assert weighted==k*(1<<(H+3))
   prev,now=k-1,k
   for i in range(h):
    r=1<<(g[i+1]+1-g[i]); b=P[i+1]//P[i]
    prev,now=r*prev//b,r*now//b
   assert prev==0 and now>0
   ratios=[(W+8)/(8*k),W/(8*(k+k**.5*B)),sum(4.**(-i) for i in g[1:])/k**2 if all(y<=x+1 for x,y in zip(g,g[1:])) else 0,(W+8)/(8*k) if sorted(g)==g else 0]
   ns[1]+=ratios[2]>0;ns[2]+=ratios[3]>0
   for i,v in enumerate(ratios):
    if v>mx[i]:mx[i]=v;ex[i]=(g,k,W)
   return
  for j in range(max(g[-1]-1,0),4):run(g+[j])
 run([0]);print(ns,mx,ex)
check(9)
def triangle(m,n):
 p=1; cuts=[0]; i=0; prev=Q(1,1);g=[0]
 for j in range(1,n+1):
  st=i
  while True:
   i+=1
   if 3*p<=1<<i:p*=3
   if i-st<24:continue
   t=Q(p,1<<i)
   if Q(4,m*m)<prev-t<Q(8,m*m): break
  cuts.append(i);prev=t
  g.extend(min(x-st,i-x) for x in range(st+1,i+1))
 P=widths(i); u=m; k=1
 for s in range(i):
  u=(u<<(1+g[s+1]-g[s]))//(P[s+1]//P[s]); assert u>0
  if s+1 in cuts:assert u>=m
 for s in range(i-1,-1,-1):
  r=1<<(g[s+1]+1-g[s]); k=(k*(P[s+1]//P[s])+r-1)//r
 print(m,n,cuts[:7],cuts[-1],u,k, sum(2.**(-x) for x in g[1:]))
triangle(27,48)
