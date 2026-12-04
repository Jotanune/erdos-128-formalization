"""Resumable candidate distribution across the remaining joint-row family."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import time
from forest_shared_search import candidate,BASE,PACKAGE,joint_events

sys.path.insert(0,str(BASE/"lean_suite"))
from serial_slot import lean_slot
OUT=BASE/"build/forest-shared-blocks"
def digest(p):return sha256(p.read_bytes()).hexdigest()
def run(first,limit,seconds):
    price=BASE/"build/forest-joint-scan.json"
    old=BASE/"build/forest-correlated-blocks"
    pin={p.name:digest(p) for p in (price,PACKAGE,Path(__file__),Path(__file__).with_name("forest_shared_search.py"),
        Path(__file__).with_name("forest_correlated_panels.py"),Path(__file__).with_name("forest_joint_panels.py"))}
    with lean_slot():
        d=json.loads(price.read_bytes())
        passed=set(d["passed_events"]); known=set()
        for f in old.glob("*.json"):
            rows=json.loads(f.read_bytes())["rows"];known.update(r["event"] for r in rows)
        prior=set(json.loads(f.read_bytes())["event"] for f in (BASE/"build/forest-joint-correlated").glob("*.json"))
        wanted={eid for name,h in d["blocks"].items() for eid in json.loads((BASE/"build/forest-joint-blocks"/name).read_bytes())["inspected"]}-passed-known-prior
        rows=[r for r in joint_events() if r[0] in wanted]
    OUT.mkdir(exist_ok=True)
    total=(len(rows)+31)//32; start=time.monotonic()
    for block in range(first,min(limit,total)):
        if time.monotonic()-start>=seconds:break
        path=OUT/f"{block:04}.json";current=rows[32*block:32*(block+1)]
        ids=[t[0] for t in current]
        if path.exists():
            old=json.loads(path.read_bytes());assert old["sources"]==pin and old["inspected"]==ids
            continue
        result=[]
        for eid,box,ev in current:
            with lean_slot():
                rec=candidate(box,ev,10,[0,1,2])
            if rec:
                rec.update(event=eid,archive_event_hash=sha256(json.dumps(ev,sort_keys=True).encode()).hexdigest())
                result.append(rec)
        tmp=path.with_suffix(".tmp")
        tmp.write_bytes((json.dumps(dict(inspected=ids,rows=result,sources=pin),default=str,separators=(",",":"))+"\n").encode())
        tmp.replace(path)
        print(block,len(result),len(current),round(time.monotonic()-start,1),flush=True)
    print("available_blocks",total)
if __name__=="__main__":run(*map(int,sys.argv[1:]))
