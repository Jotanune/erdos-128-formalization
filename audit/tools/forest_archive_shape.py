"""Regenerate the two-root topology in the historical right-first event order."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "main_paper/en/anc/forest.zip"

def shape():
    with ZipFile(ARCHIVE) as books:
        payload = books.read("forest.json")
    events = json.loads(payload)["events"]
    tags = sorted({e["why"] for e in events if "why" in e})
    assert len(tags) == 15
    alphabet = {tag:chr(ord("a")+k) for k,tag in enumerate(tags)}
    symbols = [str(e["split"]) if "split" in e else alphabet[e["why"]] for e in events]
    assert set(symbols) == set("0123") | set(alphabet.values())
    stack = []
    for c in reversed(symbols):
        if c in "0123":
            upper, lower = stack.pop(), stack.pop()
            stack.append(lower+upper)
        else:
            stack.append(1)
    assert stack == [189,98886]
    data = "".join(reversed(symbols))
    src = "\n".join(("import Main_ForestArchiveShape","namespace SparseHalfSuite.Cuts.Archive.Historical",
        'def tape : String := "'+data+'"',
        "theorem counts : census tape 189 98886=true:=by native_decide",
        "end SparseHalfSuite.Cuts.Archive.Historical",
        "#print axioms SparseHalfSuite.Cuts.Archive.Historical.counts",""))
    record = dict(archive_sha256=sha256(ARCHIVE.read_bytes()).hexdigest(),
                  member_sha256=sha256(payload).hexdigest(),alphabet=alphabet,
                  topology_sha256=sha256(data.encode()).hexdigest(), events=len(events),
                  root_leaves=stack, split_and_tag_counts=dict(sorted(Counter(symbols).items())),
                  lean_sha256=sha256(src.encode()).hexdigest())
    return src, record

if __name__ == "__main__":
    src, record = shape()
    (ROOT/"lean_suite/Main_ForestArchiveInstance.lean").write_bytes(src.encode())
    (ROOT/"build/forest-archive-shape.json").write_bytes((json.dumps(record,indent=2)+"\n").encode())
    print(record)
