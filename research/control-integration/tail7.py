"""Finite realization of active-stop histories. Terminal lock is a greatest invariant."""
from pricing import need,nat
from functools import lru_cache
class Emergency:
    def __init__(self,graph):
        self.g=graph;need(isinstance(graph,dict) and graph,'empty machine')
        Z=set()
        for s,v in graph.items():
            need(type(v.get('quiet'))==bool and set(v)<=set('quiet idle actions'.split()),'machine fields')
            if v['quiet']:
                Z.add(s)
                need('idle' in v and not v.get('actions'),'explicit idle edges')
                for t,b in v['idle']:need(t in graph and type(b)==bool,'idle outcome')
            else:
                need('actions' in v and not v.get('idle'),'active actions')
                for x in v['actions'].values():
                    for y,t,d,c,b in x:
                        need(t in graph and type(y)==str and nat(d)>0 and type(b)==bool,'active outcome')
                        nat(c)
        while True:
            X={s for s in Z if all(t in Z and b for t,b in graph[s]['idle'])}
            if X==Z:break
            Z=X
        self.locked=sorted(Z)
    def solve(self,cells):
        need(bool(cells),'empty interruption profile')
        def narrow(rows):
            # Same physical state only; hidden budgets never change transition support.
            p={}
            for s,t,c in rows:
                need(s in self.g and nat(t)<=80,'state or horizon (max 80)');nat(c)
                a,b=p.get(s,(t,c));p[s]=min(a,t),min(b,c)
            return tuple((s,t,c) for s,(t,c) in sorted(p.items()))
        @lru_cache(None)
        def go(B):
            if any(self.g[s]['quiet'] and s not in self.locked for s,t,c in B):
                return False,{'cause':'unsafe idle continuation'}
            active=[r for r in B if not self.g[r[0]]['quiet']]
            if not active:return True,{'locked':True}
            options=sorted({a for s,t,c in active for a in self.g[s]['actions']})
            reject={}
            for a in options:
                kids={}
                for s,t,c in active:
                    outs=self.g[s]['actions'].get(a)
                    if not outs:reject[a]=['blocked',s];break
                    for z,j,u,h,ok in outs:
                        if not ok or u>t or h>c:
                            reject[a]=['unauthorized' if not ok else 'time' if u>t else 'harm',s,j,u,h,t,c]
                            break
                        kids.setdefault(z,[]).append((j,t-u,c-h))
                    if a in reject:break
                if a in reject:continue
                follow={}
                for z,r in sorted(kids.items()):
                    ok,w=go(narrow(r))
                    if not ok:reject[a]=['child',z,w];break
                    follow[z]=w
                if a not in reject:return True,{'action':a,'after':follow}
            return False,{'cause':'no robust choice','details':reject}
        out={z:go(narrow(l)) for z,l in cells.items()}
        return dict(possible=all(v[0] for v in out.values()),results=out,locked=self.locked)
