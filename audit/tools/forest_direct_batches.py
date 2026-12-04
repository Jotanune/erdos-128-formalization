"""Build resumable exact geometric certificates on disjoint blocks of remaining leaves."""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
from forest_supplemental_neighbours import remaining_boxes
from forest_direct_certificates import witness
from forest_guard_boxes import BASE

BLOCK = 500
DIRECTORY = BASE / "build" / "forest-direct-batches"
def version():
    inputs = [Path(__file__), BASE/"tools/forest_direct_certificates.py", BASE/"tools/forest_direct_data.py",
              BASE/"tools/forest_supplemental_neighbours.py", BASE/"main_paper/en/anc/forest.zip"]
    return {f.name: sha256(f.read_bytes()).hexdigest() for f in inputs}

def windows(rows):
    if not rows:return
    box=tuple((min(r[2][k][0] for r in rows),max(r[2][k][1] for r in rows)) for k in range(4))
    # The input formula for psi has one polynomial on each side.
    proof=None if box[0][0]<Fraction(3,8)<box[0][1] else witness(box)
    if proof:
        yield dict(box=box,witness=proof,events=[row[0] for row in rows])
    elif len(rows)>1:
        mid=len(rows)//2
        yield from windows(rows[:mid])
        yield from windows(rows[mid:])

def batches(start,stop):
    DIRECTORY.mkdir(exist_ok=True)
    records=list(remaining_boxes())
    stamp=version()
    for block in range(start,min(stop,(len(records)+BLOCK-1)//BLOCK)):
        path=DIRECTORY / f"{block:03}.json"
        if path.exists():
            old=json.loads(path.read_bytes())
            assert old["inputs"]==stamp and old["block"]==block
            continue
        rows=records[block*BLOCK:(block+1)*BLOCK]
        groups=list(windows(rows))
        found={e for group in groups for e in group["events"]}
        result={"block":block,"inputs":stamp,"first":rows[0][0],"last":rows[-1][0],"leaves":len(rows),
                "accepted":len(found),"labels":dict(Counter(why for e,why,box in rows if e in found)),"groups":groups}
        tmp=path.with_suffix(".tmp")
        tmp.write_text(json.dumps(result,default=str,separators=(",",":"))+"\n",encoding="utf-8")
        tmp.replace(path)
        print(block,len(groups),len(found),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--start",type=int,default=0);parser.add_argument("--stop",type=int,default=137)
    opts=parser.parse_args()
    batches(opts.start,opts.stop)
