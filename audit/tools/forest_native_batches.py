"""Check actual archived moment leaves, in checkpointed batches through Lean."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

from forest_native_build import BASE, NATIVE, OUT, digest
from forest_native_run import run
from forest_joint_panels import PACKAGE, joint_events
from forest_joint_packed import encode
from forest_joint_batches import inputs

DIRECTORY = {"plain":"forest-joint-blocks", "smooth":"forest-correlated-blocks"}
AX = {"propext","Classical.choice","Lean.ofReduceBool","Quot.sound"}


def source(kind, name, rows):
    ns = "SparseHalfSuite." + name
    body = "|".join(encode(r) for r in rows)
    return "\n".join(("import Main_ForestPricedTable", "namespace "+ns,
        "open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels.DegreeTape",
        'def data : String := "'+body+'"',
        f"theorem checked : pricedTable .{kind} data {len(rows)} = true := by native_decide",
        "theorem certified {T : ℚ} (lo : bandBottom ≤ T) (hi : T ≤ bandTop) :",
        f"    ∃ rows, readJoints data = some rows ∧ rows.length = {len(rows)} ∧",
        "      ∀ r ∈ rows, JointBox (T : ℝ) r.region.box := by",
        f"  exact shared_table_rows .{kind} data {len(rows)}",
        "    (by simpa only [priced_table_eq] using checked) lo hi",
        "end "+ns, "#print axioms "+ns+".checked", "#print axioms "+ns+".certified",""))


def put(path, data):
    if path.exists():
        assert path.read_bytes() == data, str(path)
    else:
        path.write_bytes(data)


def pins(kind):
    if kind == "plain":
        return inputs()
    files = [BASE/"build/forest-joint-scan.json", PACKAGE,
             BASE/"tools/forest_correlated_batches.py", BASE/"tools/forest_correlated_panels.py"]
    return {f.name:digest(f) for f in files}


def archive_matches(rows, events):
    result = []
    for row in rows:
        number = row["event"]
        box, e = events[number]
        assert box == tuple(tuple(map(Fraction,ab)) for ab in row["region"])
        assert e["coefficients"] == row["coefficients"] and e.get("upper_price",False) == row["fixed"]
        assert tuple(map(Fraction,e["ceilings"])) == tuple(Fraction(row["energy"]["base"][i]) for i in (5,14))
        expected = sha256(json.dumps(e,sort_keys=True).encode()).hexdigest()
        assert expected == row["archive_event_hash"]
        result.append({"event":number, "archive_event_sha256":expected})
    assert len({r["event"] for r in result}) == len(rows)
    return result


def pack(kind, block, offset, rows, events, index, proof_pins, manifest_hash):
    name = f"JointNative{kind.capitalize()}{block:04}x{offset:03}n{len(rows):03}"
    src = OUT / (name+".lean")
    obj = OUT / (name+".olean")
    receipt = OUT/(name+".receipt.json")
    put(src,source(kind,name,rows).encode())
    meta = {"kind":kind,"block":block,"offset":offset,"source_sha256":digest(src),"index_sha256":index,
            "original_sources":proof_pins,"native_manifest_sha256":manifest_hash,
            "records":archive_matches(rows,events)}
    if receipt.exists():
        old = json.loads(receipt.read_bytes())
        assert all(old[k] == v for k,v in meta.items())
        assert old["object_sha256"] == digest(obj)
        assert old["log_sha256"] == digest(OUT/(name+".log.json"))
        return True
    args = [*NATIVE,"-o",obj.name,src.name]
    log = OUT/(name+".log.json")
    cached = json.loads(log.read_bytes()) if obj.is_file() and log.is_file() else {}
    if (cached.get("returncode") == 0 and cached["command"][-len(args):] == args
            and cached.get("source_sha256") == digest(src) and cached.get("object_sha256") == digest(obj)):
        r = cached
    else:
        r = run(name,args,55)
    if r["returncode"] or not obj.exists():
        return False
    import re
    dependent = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",r["output"])
    assert [n for n,_ in dependent] == ["SparseHalfSuite."+name+"."+n for n in ("checked","certified")]
    assert all({a.strip() for a in s.split(",")} == AX for _,s in dependent)
    assert "warning:" not in r["output"]
    meta.update(object_sha256=digest(obj),elapsed_s=r["seconds"],axioms=sorted(AX),
                log_sha256=digest(OUT/(name+".log.json")),declarations=[n for n,_ in dependent])
    put(receipt,(json.dumps(meta,indent=2)+"\n").encode())
    return True


def batches(kind, block, offset, count, cap):
    manifest_hash = digest(OUT/"build-manifest.json")
    proof_pins = pins(kind)
    bf = BASE/"build"/DIRECTORY[kind]/(f"{block:04}.json")
    raw = json.loads(bf.read_bytes())
    assert raw["sources"] == proof_pins
    selected = raw["rows"][offset:offset+count]
    assert selected and len(selected) == count
    ids = {r["event"] for r in selected}
    events = {n:(box,e) for n,box,e in joint_events() if n in ids}
    i = 0
    while i < count:
        rows = selected[i:i+cap]
        if not pack(kind,block,offset+i,rows,events,digest(bf),proof_pins,manifest_hash):
            return 1
        i += len(rows)
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("kind",choices=tuple(DIRECTORY))
    for k in ("block","offset","count","cap"):
        parser.add_argument(k,type=int)
    args = parser.parse_args()
    assert 0 < args.cap <= args.count
    sys.exit(batches(**vars(args)))
