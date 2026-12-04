"""Persist the successful depth-two extensions at the original direct leaves."""
from collections import Counter
import json
from hashlib import sha256
from pathlib import Path
from forest_direct_subdivision import bounded,residual,test
from forest_direct_batches import BASE,version

FOLDER=BASE/"build/forest-direct-subdivision"
BLOCK=250
def stamp():
    return {**version(),**{p.name:sha256(p.read_bytes()).hexdigest() for p in (Path(__file__),BASE/"tools/forest_direct_subdivision.py")}}

def save(start,stop):
    FOLDER.mkdir(exist_ok=True)
    leaves=[r for r in residual() if r[1]=="momentos_directos"]
    pin=stamp()
    for block in range(start,min(stop,(len(leaves)+BLOCK-1)//BLOCK)):
        path=FOLDER/f"{block:03}.json"
        if path.exists():
            old=json.loads(path.read_bytes());assert old["stamp"]==pin and old["block"]==block
            continue
        chunk=leaves[BLOCK*block:BLOCK*(block+1)]
        out=[]
        for event,why,box in chunk:
            tree=bounded(box,2,(0,1,3,2))
            if tree:
                assert "axis" in tree
                out.append({"event":event,"region":box,"tree":tree})
        result={"block":block,"stamp":pin,"total_direct_residual":len(leaves),"inspected":len(chunk),"rows":out}
        tmp=path.with_suffix(".tmp");tmp.write_text(json.dumps(result,default=str,separators=(",",":"))+"\n",encoding="utf-8");tmp.replace(path)
        print(block,len(out),len(chunk),flush=True)

if __name__=="__main__":
    import sys
    save(int(sys.argv[1]),int(sys.argv[2]))
