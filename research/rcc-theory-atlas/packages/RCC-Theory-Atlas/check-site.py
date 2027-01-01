"""Optional source comparison. Offline. Never writes into the research package."""
from pathlib import Path
import argparse, hashlib, json
from lxml import html
base='https://www.effacermonexistence.com/'
primary='rcc dlca-u uceq-1 uceq-1-3 ouft tdr isea talek collapse'.split()
nav='axioms four-domain sectormap domain-sector'.split()
related='core1 core2 core3 hilbert uregt esl esc-external-symmetry-collapse unified-system-diagram-1 observerembedded icc experimental-fit-layer fep rod unified-system fivelayer'.split()
def sha(b):return hashlib.sha256(b).hexdigest()
def clean(s):return ' '.join(s.split())
def inspect(root, out=None):
    pages={}
    for slug in ['index',*primary,*nav,*related]:
        raw=(root/(slug+'.html')).read_bytes()
        m=html.fromstring(raw.decode('utf-8')).xpath('//main')[0]
        for el in m.xpath('.//script|.//style|.//noscript|.//svg'):el.drop_tree()
        lines=[clean(t) for t in m.itertext() if clean(t)]
        text=''.join(f'{i:03} {t}\n' for i,t in enumerate(lines,1)).encode()
        if out is not None:
            with (out/(slug+'.txt')).open('xb') as f:f.write(text)
        links=[el.get('href') for el in m.xpath('.//a[@href]')]
        children=list(dict.fromkeys(x.lstrip('/') for x in links if x not in ('','/')))
        url=base+('talek-1' if slug=='index' else slug)
        pages[slug]=dict(url=url,role=('root' if slug=='index' else 'theory' if slug in primary else 'navigation' if slug in nav else 'supplement'),
          lines=len(lines),raw_sha256=sha(raw),normalized_sha256=sha(text),
          children=children,empty_links=links.count(''))
    for k,x in [('index',primary),('rcc',nav),('axioms',related[:3]),('four-domain',related[3:])]:
        if pages[k]['children']!=x:raise ValueError(('page links changed',k))
    if set(pages)-{'index'}!={s for v in pages.values() for s in v['children']}:raise ValueError('coverage')
    return pages
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('raw',type=Path)
    ap.add_argument('--notes',type=Path,help='new directory outside this package for numbered text')
    args=ap.parse_args()
    if args.notes:
        if args.notes.resolve().is_relative_to(Path(__file__).resolve().parent):raise ValueError('use an outside directory')
        args.notes.mkdir()
    actual=inspect(args.raw,args.notes)
    expected=json.loads(Path(__file__).with_name('sources.json').read_text())
    changes=[k for k in actual if actual[k]!=expected[k]]
    mismatches=[k for k in changes if actual[k]['normalized_sha256']!=expected[k]['normalized_sha256']]
    print('pages',len(actual),'any change',changes,'different normalized body',mismatches)
    if changes:raise SystemExit(1)
