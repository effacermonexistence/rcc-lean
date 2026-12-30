import re,pathlib,sys
P=pathlib.Path
names=[]
for m in 'UCB Recover Restore JointBound SplitBound EndToEnd RefineUCB OriginUCB'.split():
 s=P('src',m+'.lean').read_text()
 ns=re.search('^namespace (\\w+)',s,re.M)[1]
 names += [ns+'.'+n for n in re.findall(r'^theorem (\w+)',s,re.M)]
assert len(names)==len(set(names))==35,names
if len(sys.argv)==1:
 print('import All')
 for n in names:print('#print axioms '+n)
else:
 rows=P(sys.argv[1]).read_text().splitlines()
 assert len(rows)==len(names)
 for line,n in zip(rows,names):
  assert line.startswith("'"+n+"' ")
  if 'does not depend on any axioms' in line:continue
  assert 'depends on axioms: [' in line and set(line.split('[')[1].strip(']').split(', '))<={'propext','Classical.choice','Quot.sound'}
 print('PASS',len(names),'new declarations')
