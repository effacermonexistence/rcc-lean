"""Can the 29-test family be shortened to 28 by replacing a few tests?
Pure Python. --four also searches the four-deletion family.
An unsuccessful certificate search is NOT evidence of feasibility.
"""
from itertools import combinations
from collections import Counter
import hashlib,sys
from cube import published29,submasks

def graph(lost,mask):
    partners={}
    for sub in submasks(mask):
        for i,j in lost.get(sub,()):
            partners.setdefault(i,[]).append(j)
            partners.setdefault(j,[]).append(i)
    return partners

def certificate(partners,k):
    # k deleted, k-1 free replacement bits; find a conflicting clique of size 2^(k-1)+1.
    # The partner points can be shared across several edges.
    def cover(vertices):
        points=set(vertices)
        needs=[]
        for i,j in combinations(vertices,2):
            choices={p^t for p in (i,j) for t in partners[i^j]}
            if choices.isdisjoint(points):needs.append(choices)
        while needs:
            counts=Counter(q for row in needs for q in row)
            point=max(counts,key=lambda q:(counts[q],-q))
            points.add(point)
            needs=[row for row in needs if point not in row]
        return (vertices,points) if 24*len(points)<1024 else None

    def search(left,chosen,candidates):
        if not left:return cover(chosen)
        while len(candidates)>=left:
            i=candidates.pop()
            res=search(left-1,chosen+[i],[j for j in candidates if i^j in partners])
            if res:return res
        return None

    return search(2**(k-1),[0],sorted(partners,key=lambda i:(len(partners[i]),i)))

def verify(W,mask,k,witness):
    # Independent of the pair list, graph builder and search order.
    vertices,points=witness
    assert len(set(vertices))>2**(k-1) and set(vertices)<=points
    assert all(0<=x<1024 for x in points) and len(points)*24<1024
    for x,y in combinations(vertices,2):
        diff=(W[x]^W[y])&~mask
        # Some third row prevents x or y from being singled out on the old columns.
        assert any(z!=x and z!=y and
                   (not ((W[x]^W[z])&diff) or not ((W[y]^W[z])&diff))
                   for z in points)

def run(k):
    W,lost=published29()
    # Verify the linear indexing used in the translation argument.
    for x in range(1024):
        for j in range(10):assert W[x^(1<<j)]==W[x]^W[1<<j]
    unresolved=[];count=0;largest=0
    for deletion in combinations(range(29),k):
        mask=sum(1<<i for i in deletion)
        witness=certificate(graph(lost,mask),k)
        if not witness:
            unresolved.append(mask)
            continue
        verify(W,mask,k,witness)
        count+=1
        largest=max(largest,len(witness[1]))
    if k==3:assert count==3654
    print('Deleted',k,'certified',count,'unresolved',len(unresolved),
          'maximum certificate size',largest,flush=True)
    if unresolved:
        print('Unresolved masks: SHA-256 of decimal masks, LF after each, tuple order:',
              hashlib.sha256(''.join(str(i)+'\n' for i in unresolved).encode()).hexdigest())

if __name__=='__main__':
    if not __debug__:raise SystemExit('assertions required')
    run(3)
    if '--four' in sys.argv:run(4)
