"""Reproduce the four degree polytopes from their frozen certificates."""
import json
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
from census import OUT
from catalogue_selected_support import SHELF

FIELDS = ("labels", "adjacency", "omega", "k", "sum_omega", "threshold", "scale", "vertices")
PUBLIC_MAIN = '''
def check_degree_profiles(path):
    data = json.loads(path.read_bytes())
    variants = [("y","v3"), (), ("y",), ("v3",)]
    orders = [11, 13, 12, 12]
    vertex_counts = [11, 13, 32, 32]
    maxima = ["3/152", "27/1444", "27/1444", "27/1444"]
    assert __debug__ and len(data) == len(variants)
    names = set(full_vega_two())
    receipts = []
    for doc, deleted, order, count, bound in zip(data, variants, orders, vertex_counts, maxima):
        assert len(doc["labels"]) == order and set(doc["labels"]) == names.difference(deleted)
        assert len(doc["omega"]) == order and len(doc["vertices"]) == count
        assert doc["k"] == 12-len(deleted) and doc["sum_omega"] == 3*doc["k"]-1
        assert isinstance(doc["scale"], int) and doc["scale"] > 0
        assert all(len(w)==order for w in doc["vertices"]+doc["profiles_at_vertices"])
        result = audit(doc, path.name, sha256(path.read_bytes()).hexdigest())
        assert result["bound"] == bound
        assert result["independent_polytope_vertex_enumeration_count"] == count
        receipts.append(result)
    assert sum(r["polar_pairs_checked"] for r in receipts) == 2338
    return receipts

if __name__ == "__main__":
    print(json.dumps(check_degree_profiles(Path(__file__).with_name("vega-degree.json")), indent=2))
'''


def verify_and_export(write=True):
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    refs=cards["checkpoint/VQ06"]["listed_sources"]
    sources={}
    for ref in refs:
        with ZipFile(SHELF/"01_INVENTARIO/copias"/ref["lote"]) as archive:
            data=archive.read(ref["ruta"])
        assert len(data)==ref["bytes"] and sha256(data).hexdigest()==ref["sha256"]
        sources[ref["id"]]=data
    old_source=sources["RIG13A"].decode("utf-8-sig")
    # Keep the original, reviewed exact determinant, polytope and polar routines.
    # The portable entry point fixes the four labelled induced graphs explicitly.
    checker=old_source[:old_source.index("def main():")].rstrip()+"\n\n"+PUBLIC_MAIN
    data=[json.loads(sources[k]) for k in ("RIG13C","RIG13D")]
    data.extend(json.loads(sources["RIG13E"])["variants"])
    certified=json.loads(sources["RIG13R"])["results"]
    public=[]
    for d in data:
        row={key:d[key] for key in FIELDS}
        row["profiles_at_vertices"]=d["profiles_at_vertices"] if "profiles_at_vertices" in d else d["winner"]["profiles"]
        row["maximum_twice_polar"]=d.get("maximum_twice_polar",d.get("winner",{}).get("maximum_twice_polar"))
        row["polar_bound"]=d.get("polar_bound",d.get("winner",{}).get("bound"))
        public.append(row)
    body=(json.dumps(public,separators=(",",":"))+"\n").encode()
    for lang in ("en","es"):
        dest=OUT/"main_paper"/lang/"anc"
        if write:
            dest.mkdir(exist_ok=True)
        for file,value in (("vega-degree.json",body),("check-degree-profiles.py",checker.encode())):
            path=dest/file
            if not path.exists() or path.read_bytes()!=value:
                assert write, f"Ancillary member changed: {path.name}"
                path.write_bytes(value)
    path=OUT/"main_paper/en/anc/vega-degree.json"
    code={"__name__":"degree_tables","__file__":str(path.with_name("check-degree-profiles.py"))}
    exec(compile(checker,code["__file__"],"exec"),code)
    checked=code["check_degree_profiles"](path)
    omit={"input","sha256"}
    assert [{k:v for k,v in r.items() if k not in omit} for r in checked]==[
        {k:v for k,v in r.items() if k not in omit} for r in certified]
    assert all(r["determinant_by_integer_Bareiss"]==-(r["k"]) for r in checked)
    doc=dict(statement="For finite ordinary triangle-free G of order n, minimum degree at least 13n/38 implies a set of floor(n/2) vertices spanning at most n^2/50 edges.",
        bounds=["13/38","11/32","19/56","1/50","3/152","27/1444"],types=[11,13,12,12],
        total_pairs=sum(r["polar_pairs_checked"] for r in checked),records=checked,primary=refs,
        external=[dict(statement="Brandt–Thomassé classification under minimum degree strictly greater than n/3 and regular weights of each Vega graph",citation="Łuczak, Polcyn and Reiher, Theorem 5.1 and Fact 4.2",url="https://doi.org/10.1002/jgt.22682"),
                  dict(statement="Sparse half for graphs homomorphic to an Andrásfai graph",citation="Bedenknecht, Mota, Reiher and Schacht, Theorem 1.2",url="https://doi.org/10.1002/jgt.22372")],
        public_data_sha256=sha256(body).hexdigest(),public_checker_sha256=sha256(checker.encode()).hexdigest(),
        finite_verification="Exact integers and Fraction: the full vertex set, feasible profiles and every ordered polar pair; the four labelled bases are reconstructed independently.",
        lean_status="The independent end-to-end theorem SparseHalfSuite.VegaDegree.minimum_degree_sparse is audited separately in build/catalogue-degree-formal.json, including the three typed published inputs.")
    out=OUT/"build/catalogue-vega-degree.json"
    if write:
        out.write_text(json.dumps(doc,ensure_ascii=False,indent=2)+"\n","utf-8",newline="\n")
    else:
        assert doc==json.loads(out.read_bytes())
    return doc

if __name__=="__main__":
    d=verify_and_export()
    print(d["total_pairs"],d["bounds"],d["public_data_sha256"])
