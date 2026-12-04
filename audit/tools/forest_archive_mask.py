"""Compress the logical footprint of an immutable physical traversal for the final union."""
from hashlib import sha256
from pathlib import Path
import json,re,sys
from forest_upper_baseline import BASE,generate
HUB=BASE/"lean_suite"
def metadata(name):
    if not re.fullmatch(r"Main_ForestArchiveUpper[A-Za-z0-9_]+",name):
        raise ValueError(name)
    source=(HUB/(name+".lean")).read_bytes()
    receipt=json.loads((HUB/"receipts"/(name+".json")).read_bytes())
    assert sha256(source).hexdigest()==receipt["source"] and sha256((HUB/(name+".olean")).read_bytes()).hexdigest()==receipt["olean"]
    namepart=name.removeprefix("Main_ForestArchive")
    scope="SparseHalfSuite.Cuts.Archive.Historical."+namepart
    assert "'"+scope+".accepted'" in receipt["output"] and "'"+scope+".physical'" in receipt["output"]
    if namepart=="UpperBaseline":
        raw,rec=generate()
        assert raw.encode()==source
        indices=re.search(r'def indices : String := "([^"]+)"',raw)[1].split("/")
        events={e for e,v in enumerate(indices,1) if v}
        assert len(events)==rec["selected"]
    else:
        d=json.loads((BASE/"build/forest-upper-books"/(name+".json")).read_bytes())
        assert d["source"]==receipt["source"]
        events={int(e) for e in d["events"]}
        assert len(events)==d["count"]
    return scope,events

def render(name):
    scope,events=metadata(name)
    flag="".join("1" if e in events else "0" for e in range(max(events)+1))
    short=name.removeprefix("Main_ForestArchiveUpper")
    mod="Main_ForestMask"+short
    ns="SparseHalfSuite.Cuts.Archive.Historical.Mask"+short
    src="\n".join(("import Main_ForestArchiveBitCohort","import "+name,
          "namespace "+ns,"open SparseHalfSuite.Cuts.Archive",
          f'def addresses := bits "{flag}"',
          "theorem checked : agreesOn addresses (fun e=>("+scope+".book e).isSome)=true:=by native_decide",
          "def cover : UpperCover Historical.tape :=",
          f"  indexedBits {len(events)} {scope}.book {scope}.accepted addresses checked",
          "end "+ns,"#print axioms "+ns+".checked",""))
    return mod,ns,src,events

def write(name):
    mod,_,src,events=render(name)
    path=HUB/(mod+".lean")
    if (HUB/"receipts"/(mod+".json")).is_file():assert path.read_bytes()==src.encode()
    elif not path.exists() or path.read_bytes()!=src.encode():path.write_bytes(src.encode())
    print(mod,len(events))
if __name__=="__main__":
    for name in sys.argv[1:]:write(name)
