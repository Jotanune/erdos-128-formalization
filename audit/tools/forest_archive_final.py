"""Specialize the shifted closed-simplex theorem only after every original upper leaf is consumed."""
import json,re,sys
from itertools import chain
from hashlib import sha256
from zipfile import ZipFile
from forest_upper_baseline import BASE, PACKAGE
from forest_archive_mask import metadata,render,HUB

def minimal_covers():
    with ZipFile(PACKAGE) as z:
        events=json.loads(z.read("forest.json"))["events"]
    wanted={k for k,e in enumerate(events[:2*98886-1],1) if "split" not in e}
    assert len(wanted)==98886
    books={}
    for rec in (HUB/"receipts").glob("Main_ForestArchiveUpper*.json"):
        _,ids=metadata(rec.stem)
        assert ids<=wanted
        books[rec.stem]=ids
    chosen=[]
    remaining=set(wanted)
    while remaining and books:
        name=max(sorted(books),key=lambda q:len(books[q]&remaining))
        if not (books[name]&remaining):break
        remaining.difference_update(books.pop(name))
        chosen.append(name)
    return chosen, remaining

def final_source():
    names,remaining=minimal_covers()
    if remaining:
        raise ValueError(f"{len(remaining)} leaves lack a formally checked original upper traversal; first {min(remaining)}")
    book_manifest=BASE/"build/forest-complete-cover.json"
    if book_manifest.is_file():
        sealed=json.loads(book_manifest.read_bytes())
        assert sealed["archive"]==sha256(PACKAGE.read_bytes()).hexdigest() and sealed["upper"]==98886 and sealed["lower"]==189
        names=sealed["traversals"]
        assert len(set(names))==len(names)
        all_events=set()
        for name in names:
            _,ids=metadata(name)
            all_events.update(ids)
        assert len(all_events)==98886
    modules=[];leaves=[]
    for name in names:
        mod,ns,src,_=render(name)
        rec=json.loads((HUB/"receipts"/(mod+".json")).read_bytes())
        assert (HUB/(mod+".lean")).read_bytes()==src.encode() and sha256(src.encode()).hexdigest()==rec["source"]
        assert sha256((HUB/(mod+".olean")).read_bytes()).hexdigest()==rec["olean"] and ns+".checked'" in rec["output"]
        modules.append(mod);leaves.append(ns+".cover")
    def combine(parts):
        if len(parts)==1:return parts[0]
        n=len(parts)//2
        return "(UpperCover.combine "+combine(parts[:n])+" "+combine(parts[n:])+")"
    ns="SparseHalfSuite.Cuts.Archive.Historical.Entire"
    out=["import Main_ForestArchiveCohort", *("import "+m for m in modules),
         "namespace "+ns,"open Forest Minimum PathStructure DegreeReduction FiniteRows",
         "def allBooks : UpperCover Historical.tape := "+combine(leaves),
         "theorem full : allBooks.full=true:=by native_decide",
         "theorem universal {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]",
         "    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : R3Spectral.V I}",
         "    (hw : capacities w) (bcl : R4Rounding.LargeCut (2/47))",
         "    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25)) :",
         "    beta (matrixOf E) w < (49/2000:ℝ)-1/2^7000000 :=",
         "  historical_margin sy ir tf hw bcl low high allBooks full",
         "theorem nominal {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]",
         "    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : R3Spectral.V I}",
         "    (hw : capacities w) (bcl : R4Rounding.LargeCut (2/47))",
         "    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25)) :",
         "    beta (matrixOf E) w < (49/2000:ℝ) :=",
         "  (universal sy ir tf hw bcl low high).trans (sub_lt_self _ (one_div_pos.mpr (pow_pos (by norm_num : (0:ℝ)<2) _)))",
         "end "+ns,"#print axioms "+ns+".full","#print axioms "+ns+".universal","#print axioms "+ns+".nominal",""]
    return "\n".join(out),names

if __name__=="__main__":
    if "--classify" in sys.argv:
        names,left=minimal_covers()
        print(len(left),names)
    else:
        text,names=final_source()
        path=HUB/"Main_ForestArchiveEntire.lean"
        if path.exists():assert path.read_bytes()==text.encode()
        else:path.write_bytes(text.encode())
        manifest=BASE/"build/forest-complete-cover.json"
        data=dict(archive=sha256(PACKAGE.read_bytes()).hexdigest(),upper=98886,lower=189,
                  traversals=names,source=sha256(text.encode()).hexdigest())
        if manifest.is_file():assert json.loads(manifest.read_bytes())==data
        else:manifest.write_bytes((json.dumps(data,indent=2)+"\n").encode())
        print(path.name,names)
