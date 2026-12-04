"""One-thread replay of archived coefficients on the closed threshold band. Resume per block."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys
import time
from forest_joint_panels import BASE, candidate, joint_events, PACKAGE
from forest_direct_subdivision import residual
sys.path.insert(0,str(BASE/"lean_suite"))
from serial_slot import lean_slot

BLOCK=64
FOLDER=BASE/"build/forest-joint-blocks"
def inputs():
    files=["forest_joint_panels.py","forest_joint_batches.py","forest_neighbour_boxes.py","forest_direct_certificates.py","forest_direct_data.py","forest_guard_boxes.py"]
    return {f:sha256((BASE/"tools"/f).read_bytes()).hexdigest() for f in files}|{"forest.zip":sha256(PACKAGE.read_bytes()).hexdigest()}

def scan(start,stop,depth):
    with lean_slot():
        missing={i for i,tag,_ in residual() if tag=="momentos_conjuntos"}
        events=[e for e in joint_events() if e[0] in missing]
    assert len(events)==20076
    FOLDER.mkdir(exist_ok=True)
    pin=inputs()
    start_time=time.monotonic()
    for block in range(start,min(stop,(len(events)+BLOCK-1)//BLOCK)):
        if time.monotonic()-start_time>2400:break
        path=FOLDER/f"{block:04}.json"
        if path.exists():
            old=json.loads(path.read_bytes());assert old["sources"]==pin and old["depth"]==depth
            continue
        chunk=events[BLOCK*block:BLOCK*(block+1)]
        rows=[];modes=Counter()
        for idx,region,event in chunk:
            with lean_slot():
                certificate=candidate(region,event,depth)
            if certificate:
                rows.append(dict(event=idx,archive_event_hash=sha256(json.dumps(event,sort_keys=True).encode()).hexdigest(),**certificate))
                modes["centered-fast" if event.get("fast") else "centered" if event.get("centered") else "upper-cut" if event.get("upper_price") else "varying-cut"]+=1
        data=dict(block=block,depth=depth,sources=pin,inspected=[e[0] for e in chunk],modes=modes,rows=rows)
        temp=path.with_suffix(".tmp")
        temp.write_text(json.dumps(data,default=str,separators=(",",":"))+"\n",encoding="utf-8")
        temp.replace(path)
        print(block,len(rows),len(chunk),round(time.monotonic()-start_time,1),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("start",type=int);p.add_argument("stop",type=int);p.add_argument("--depth",type=int,default=10)
    a=p.parse_args();scan(a.start,a.stop,a.depth)
