"""Audit actual Lean instances and deduplicate archive events; no count from generated code alone."""
from hashlib import sha256
import json
from pathlib import Path
import re
from forest_native_build import BASE, OUT, digest
from forest_native_batches import archive_matches, pins, AX, source, DIRECTORY
from forest_joint_packed import encode
from forest_joint_panels import joint_events


def build_index():
    manifest = json.loads((OUT/"build-manifest.json").read_bytes())
    for name,pin in manifest["files"].items():
        assert digest(OUT/name) == pin
    records = []
    six = OUT/"native-six-plain.json"
    if six.exists():
        records.append((six, "BenchPlain", "plain-six-ir", "plain", 2, 0, 6, "SparseHalfSuite.NativeBenchPlain.checked"))
    for f in sorted(OUT.glob("JointNative*.receipt.json")):
        d = json.loads(f.read_bytes())
        name = f.name.removesuffix(".receipt.json")
        records.append((f,name,name,d["kind"],d["block"],d["offset"],len(d["records"]),d["declarations"][-1]))
    found = {}
    packages = []
    checked = []
    for f,name,logname,kind,block,offset,count,decl in records:
        proof = json.loads(f.read_bytes())
        assert digest(OUT/(name+".lean")) == proof["source_sha256"]
        assert digest(OUT/(name+".olean")) == proof["object_sha256"]
        log = OUT/(logname+".log.json")
        assert digest(log) == proof["log_sha256"]
        r = json.loads(log.read_bytes())
        assert r["returncode"] == 0 and r["seconds"] < 60 and r["threads"] == 1
        assert r["command"][-2:] == [name+".olean",name+".lean"]
        assert manifest["proof_flags"] == r["command"][-7:-3]
        m = re.search(re.escape("'"+decl+"' depends on axioms: [")+r"([^\]]+)\]",r["output"])
        assert m and {v.strip() for v in m[1].split(",")} == AX
        assert "warning:" not in r["output"]
        assert digest(OUT/"build-manifest.json") == proof["native_manifest_sha256"]
        bf = BASE/"build"/DIRECTORY[kind]/(f"{block:04}.json")
        d = json.loads(bf.read_bytes())
        assert digest(bf) == proof.get("index_sha256",proof.get("archive_sha256"))
        assert d["sources"] == pins(kind)
        rows = d["rows"][offset:offset+count]
        assert len(rows)==count
        s = (OUT/(name+".lean")).read_text(encoding="utf-8")
        if name == "BenchPlain":
            assert re.search(r'def data : String:="([^"]+)"',s)[1].split('|') == [encode(row) for row in rows]
            assert 'theorem checked : pricedTable .plain data 6=true:=by native_decide' in s
        else:
            assert s == source(kind,name,rows)
        assert [row["event"] for row in rows] == [p["event"] for p in proof["records"]]
        for row in rows:
            e = row["event"]
            if e in found:
                assert found[e]["archive_event_hash"] == row["archive_event_hash"]
            else:
                found[e] = row
        checked.append((rows,proof["records"]))
        packages.append(dict(module=name, receipt=f.name, receipt_sha256=digest(f), statement=decl,
            source_sha256=proof["source_sha256"], olean_sha256=proof["object_sha256"], wall_s=r["seconds"],
            events=[row["event"] for row in rows], workloads={str(row["event"]):[sum(map(len,row["grids"])),row["energy"]["n"]] for row in rows}))
    events = {i:(box,e) for i,box,e in joint_events() if i in found}
    for rows,expected in checked:
        assert archive_matches(rows,events) == expected
    return dict(native_manifest_sha256=digest(OUT/"build-manifest.json"), modules=packages,
                leaf_count=len(found), events=sorted(found),
                logical_bridge=["priced_table_eq","shared_table_rows"],
                note="Each event is counted once; these IDs must additionally be unioned with other mechanisms' IDs.")


if __name__ == "__main__":
    d = build_index()
    (OUT/"verified-events.json").write_text(json.dumps(d,indent=2)+"\n",encoding="utf-8")
    print(f"{d['leaf_count']} distinct original events, {len(d['modules'])} checked Lean modules")
