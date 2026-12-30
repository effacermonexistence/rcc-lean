set -eu
export LEAN_PATH=.
lean --version
for m in Renewal Coalitions MetaAudit Foundations Dynamics Unified Limits Example;do
 lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
python - <<'PY'
import re,pathlib
items=['Foundations','Dynamics','Unified','Limits','Example']
p=['import '+m for m in items]
for m in items:
 for ns,block in re.findall(r'namespace (\w+)\n(.*?)\nend \1',pathlib.Path(m+'.lean').read_text(),re.S):
  p+=['#print axioms '+ns+'.'+x for x in re.findall(r'^theorem (\w+)',block,re.M)]
assert len(p)==29,len(p)
pathlib.Path('Audit.lean').write_text('\n'.join(p)+'\n')
PY
lean Audit.lean > ax.log
python - <<'PY'
import re
s=open('ax.log').read()
assert len(s.splitlines())==24
for x in re.findall(r'axioms: \[(.*?)\]',s):assert set(x.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
print('24 declarations checked')
PY
