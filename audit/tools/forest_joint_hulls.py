"""One physical certificate may contain many original x-intervals on the same fiber."""
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

from forest_joint_clip_production import BASE, BASELINE, sectors, refine
from forest_efficiency_worker import bind

FOLDER=BASE/'build/forest-joint-hulls'
def fibers():
    groups=defaultdict(list)
    for event,box in sectors():
        groups[box[1:]].append((event,box))
    return sorted((sorted(g,key=lambda r:r[1][0]) for g in groups.values()),key=lambda g:(-len(g),g[0][1],g[0][0]))

def cover(rows,allow_single=False):
    if len(rows)<2 and not allow_single:return
    box=((min(b[0][0] for _,b in rows),max(b[0][1] for _,b in rows)),*rows[0][1][1:])
    tokens=refine(box,10,[100])
    if tokens:
        yield dict(box=box,events=[e for e,_ in rows],tokens=tokens)
    elif len(rows)>1:
        mid=len(rows)//2
        yield from cover(rows[:mid],allow_single);yield from cover(rows[mid:],allow_single)

def run(first,last,budget):
    start=time.monotonic();groups=fibers();FOLDER.mkdir(exist_ok=True)
    pins={p.name:sha256(p.read_bytes()).hexdigest() for p in (BASELINE,Path(__file__),Path(__file__).with_name('forest_joint_clip_production.py'))}
    for i,rows in enumerate(groups[first:last],first):
        if time.monotonic()-start>=budget:break
        path=FOLDER/f'{i:04}.json'
        if path.exists():
            old=json.loads(path.read_bytes());assert old['inputs']==pins and old['events']==[e for e,_ in rows]
            continue
        found=list(cover(rows));ids=[e for g in found for e in g['events']]
        assert len(set(ids))==len(ids)
        data=dict(inputs=pins,events=[e for e,_ in rows],groups=found)
        tmp=path.with_suffix('.tmp')
        tmp.write_bytes((json.dumps(data,default=str,separators=(',',':'))+'\n').encode());tmp.replace(path)
        print(i,len(rows),len(ids),len(found),round(time.monotonic()-start,1),flush=True)

if __name__=="__main__":
    bind(int(sys.argv[1]));run(*map(int,sys.argv[2:]))
