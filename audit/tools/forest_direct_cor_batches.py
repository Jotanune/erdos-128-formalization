"""Try one enclosing box for successive direct leaves, bisect the list on failure."""
from fractions import Fraction as F
import json
from hashlib import sha256
from pathlib import Path
import sys,time
from forest_direct_correlated import candidate,remaining,BASE,PACKAGE
sys.path.insert(0,str(BASE/"lean_suite"))
from serial_slot import lean_slot
DIR=BASE/"build/forest-direct-cor-blocks"
SIZE=64

def groups(chunk):
    hull=tuple((min(v[1][k][0] for v in chunk),max(v[1][k][1] for v in chunk)) for k in range(4))
    reason,proof=candidate(hull)
    if proof:
        yield dict(events=[v[0] for v in chunk],region=hull,proof=proof)
    elif len(chunk)>1:
        m=len(chunk)//2
        yield from groups(chunk[:m]);yield from groups(chunk[m:])
    else:
        yield dict(events=[chunk[0][0]],region=hull,reason=reason)

def run(start,length):
    DIR.mkdir(exist_ok=True)
    with lean_slot(): rows=list(remaining())
    sources={p.name:sha256(p.read_bytes()).hexdigest() for p in (PACKAGE,Path(__file__),Path(__file__).with_name('forest_direct_correlated.py'))}
    for block in range(start,min(start+length,(len(rows)+SIZE-1)//SIZE)):
        part=rows[block*SIZE:(block+1)*SIZE]
        ids=[t[0] for t in part];path=DIR/f"{block:04}.json"
        if path.exists():
            old=json.loads(path.read_bytes());assert old["sources"]==sources and old["events"]==ids;continue
        then=time.monotonic()
        with lean_slot(): found=list(groups(part))
        tmp=path.with_suffix(".tmp")
        tmp.write_text(json.dumps(dict(sources=sources,events=ids,groups=found),default=str,separators=(",",":"))+"\n",encoding="utf-8")
        tmp.replace(path)
        print(block,len(found),sum(len(g["events"]) for g in found if 'proof' in g),round(time.monotonic()-then,2),flush=True)

if __name__=="__main__":run(*map(int,sys.argv[1:]))
