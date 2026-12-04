"""Locate additional archived leaves inside boxes already verified by the Lean kernel."""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import zipfile

BASE = Path(__file__).resolve().parents[1]
FAMILIES = ("guard", "pure", "neighbour")


class TableIndex:
    def __init__(self, boxes):
        self.full = (1 << len(boxes)) - 1
        self.bounds = []
        for ax in range(4):
            for side in range(2):
                at = {}
                for index, box in enumerate(boxes):
                    coord = box[ax][side]
                    at[coord] = at.get(coord, 0) | 1 << index
                values = sorted(at)
                prefix = [0]
                for coord in values:
                    prefix.append(prefix[-1] | at[coord])
                self.bounds.append((values, prefix))

    @lru_cache(maxsize=16384)
    def interval(self, axis, low, high):
        xs, left = self.bounds[2 * axis]
        ys, right = self.bounds[2 * axis + 1]
        return left[bisect_right(xs, low)] & ~right[bisect_left(ys, high)]

    def enclosing(self, box):
        bits = self.full
        for axis, (low, high) in enumerate(box):
            bits &= self.interval(axis, low, high)
            if not bits:
                return None
        return (bits & -bits).bit_length() - 1


def inventory():
    boxes, labels, archived = [], [], set()
    hashes = {}
    for family in FAMILIES:
        path = BASE / "build" / f"forest-{family}-groups.json"
        raw = path.read_bytes()
        hashes[family] = hashlib.sha256(raw).hexdigest()
        data = json.loads(raw)
        for k, row in enumerate(data["groups"]):
            boxes.append(tuple((F(a), F(b)) for a, b in row["box"]))
            labels.append((family, k))
            archived.update(row["events"])
            archived.update(sub["event"] for sub in row.get("subboxes", []))
    assert len(archived) == 29168
    return boxes, labels, archived, hashes


def locate():
    boxes, labels, archived, hashes = inventory()
    index = TableIndex(boxes)
    with zipfile.ZipFile(BASE / "main_paper/en/anc/forest.zip") as archive:
        raw = archive.read("forest.json")
    events = json.loads(raw)["events"]
    tail = ((F(0),F(1)),(F(1,25),F(2,47)),(F(0),F(1)))
    stack = [((F(1,3),F(3,8)),*tail),((F(3,8),F(23,50)),*tail)]
    found = []
    kinds = Counter()
    leaves = 0
    for number, event in enumerate(events, 1):
        box = stack.pop()
        if "split" in event:
            axis = event["split"]
            a,b = box[axis]
            m = (a+b)/2
            for cut in ((a,m),(m,b)):
                stack.append(box[:axis]+(cut,)+box[axis+1:])
            continue
        leaves += 1
        if number in archived:
            continue
        k = index.enclosing(box)
        if k is None:
            continue
        assert all(lo<=a<=b<=hi for (a,b),(lo,hi) in zip(box,boxes[k]))
        found.append(dict(event=number,family=labels[k][0],index=labels[k][1],
                          box=[[str(lo),str(hi)] for lo,hi in box]))
        kinds[event["why"]] += 1
    assert leaves==99075 and not stack
    return dict(forest_sha256=hashlib.sha256(raw).hexdigest(), table_sha256=hashes,
                archived_count=len(archived), additional_count=len(found),
                by_original_rule=dict(sorted(kinds.items())), witnesses=found)


if __name__ == "__main__":
    data = locate()
    path = BASE/"build/forest-inherited-geometry.json"
    path.write_text(json.dumps(data,ensure_ascii=False,separators=(",",":"))+"\n",encoding="utf-8")
    print({k:v for k,v in data.items() if k not in ("witnesses","table_sha256")})

