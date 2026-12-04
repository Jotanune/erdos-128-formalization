"""Compress direct receipts by first grouping equal (z,i,L) data across the archive."""
from collections import defaultdict
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json,sys,time
from forest_direct_cor_trees import BASE,PACKAGE,bind
from forest_direct_cor_batches import DIR
from forest_direct_correlated import candidate
from forest_direct_cor_empty import witness as separated
STRIPES=BASE/'build/forest-direct-cor-straight-stripes'

def catalogue():
    groups=defaultdict(list)
    for p in sorted(DIR.glob('*.json')):
        for g in json.loads(p.read_bytes())['groups']:
            if 'proof' not in g:continue
            b=tuple(tuple(map(F,ab)) for ab in g['region'])
            groups[b[1:]].append((b[0],g['events']))
    return sorted(((key,sorted(rows)) for key,rows in groups.items()),key=lambda r:(-len(r[1]),r[0]))
def cover(key,rows):
    if len(rows)<2:return
    b=((min(pair[0][0] for pair in rows),max(pair[0][1] for pair in rows)),)+key
    why,p=candidate(b)
    if not p and why in ('empty_parabola','empty_range'):p=separated(b)
    if p:
        yield dict(region=b,events=[e for q in rows for e in q[1]],proof=p)
        return
    k=len(rows)//2
    yield from cover(key,rows[:k]);yield from cover(key,rows[k:])
def run(first,last):
    STRIPES.mkdir(exist_ok=True)
    data=catalogue();pin=sha256(PACKAGE.read_bytes()).hexdigest()
    for i in range(first,min(len(data),last)):
        k,rows=data[i];p=STRIPES/f'{i:04}.json'
        if p.exists():continue
        then=time.monotonic();groups=list(cover(k,rows))
        eids=[e for g in groups for e in g['events']]
        assert len(eids)==len(set(eids))
        p.write_text(json.dumps(dict(package=pin,source=[e for v in rows for e in v[1]],groups=groups),default=str,separators=(',',':'))+'\n',encoding='utf-8')
        if i%10==0:print(i,len(rows),len(eids),len(groups),round(time.monotonic()-then,2),flush=True)
if __name__=='__main__':bind(int(sys.argv[1]));run(*map(int,sys.argv[2:]))
