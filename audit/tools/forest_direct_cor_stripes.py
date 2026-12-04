"""Share proof trees among boxes which differ in the first coordinate alone."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from hashlib import sha256
import json,sys,time
from forest_direct_cor_trees import BASE,LEGACY,PACKAGE,bind,residual,search
from forest_direct_cor_alternates import conversion
STRIPES=BASE/'build/forest-direct-cor-stripes'
def dataset():
    by=defaultdict(list)
    for e,tag,b in residual():
        if tag in LEGACY and b[0][0]>=F(3,8):
            by[b[1:]].append((b[0],e,tag))
    return sorted(((key,sorted(rows)) for key,rows in by.items()),key=lambda r:(-len(r[1]),r[0]))
def blocks(key,rows):
    if len(rows)<3:return
    # Splitting marked gaps first prevents a costly certificate for unused space.
    gaps=[rows[i+1][0][0]-rows[i][0][1] for i in range(len(rows)-1)]
    cut=max(range(len(gaps)),key=gaps.__getitem__)+1
    if gaps[cut-1]>F(2,1000):
        yield from blocks(key,rows[:cut]);yield from blocks(key,rows[cut:]);return
    b=((min(pair[0][0] for pair in rows),max(pair[0][1] for pair in rows)),)+key
    t=search(b,13,[120])
    if t:
        ids=[q[1] for q in rows];tags=[q[2] for q in rows]
        yield conversion(dict(box=b,events=ids,tags=tags,tokens=t));return
    k=len(rows)//2
    yield from blocks(key,rows[:k]);yield from blocks(key,rows[k:])
def run(first,last):
    STRIPES.mkdir(exist_ok=True)
    data=dataset();pin=sha256(PACKAGE.read_bytes()).hexdigest()
    for i in range(first,min(last,len(data))):
        k,rows=data[i];p=STRIPES/f'{i:04}.json'
        if p.exists():continue
        then=time.monotonic();records=list(blocks(k,rows))
        eids=[e for g in records for e in g['events']]
        assert len(eids)==len(set(eids))
        p.write_text(json.dumps(dict(package=pin,source=[v[1] for v in rows],groups=records),default=str,separators=(',',':'))+'\n',encoding='utf-8')
        print(i,len(rows),len(eids),len(records),round(time.monotonic()-then,2),flush=True)
if __name__=='__main__':bind(int(sys.argv[1]));run(*map(int,sys.argv[2:]))
