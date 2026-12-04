"""Generate concrete finite integer tables from the portable Vega degree certificate."""
from hashlib import sha256
import json
from pathlib import Path
from census import OUT

TABLE=OUT/"main_paper/en/anc/vega-degree.json"
NAMES=("Both","Full","WithoutY","WithoutCore")

def array(rows):
    return "#[\n"+",\n".join("  #["+",".join(map(str,row))+"]" for row in rows)+"\n]"

def source(index, kernel=True):
    d=json.loads(TABLE.read_bytes())[index]
    name=NAMES[index]
    n=len(d["labels"]);p=len(d["vertices"])
    num,den=map(int,d["polar_bound"].split("/"))
    table=f"TableHolds adj capacitiesAt halfAt {d['scale']} {num} {den}"
    return f"""import Main_VegaDegreeInteger

namespace SparseHalfSuite.VegaDegree.{name}

private def entry (t : Array (Array Nat)) (i j : Nat) : Nat :=
  ((t[i]?.getD #[])[j]?).getD 0
def matrix : Array (Array Nat) := {array(d['adjacency'])}
def vertices : Array (Array Nat) := {array(d['vertices'])}
def profiles : Array (Array Nat) := {array(d['profiles_at_vertices'])}

def adj (i j : Fin {n}) : Nat := entry matrix i j
def capacitiesAt (r : Fin {p}) (i : Fin {n}) : Nat := entry vertices r i
def halfAt (r : Fin {p}) (i : Fin {n}) : Nat := entry profiles r i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_polar_rows : {table} := by {"decide" if kernel else "native_decide"}

theorem physical_halves : (∀ r, capacities (scaled (capacitiesAt r) {d['scale']})) ∧
    (∀ r, scaled (halfAt r) {d['scale']} ∈ halves (scaled (capacitiesAt r) {d['scale']})) ∧
    ∀ r t, R3Spectral.form (fun i j => (adj i j : ℝ))
      (scaled (halfAt r) {d['scale']}) (scaled (halfAt t) {d['scale']})/2 ≤ ({num}:ℝ)/{den} :=
  table_physical all_polar_rows

end SparseHalfSuite.VegaDegree.{name}
#print axioms SparseHalfSuite.VegaDegree.{name}.all_polar_rows
#print axioms SparseHalfSuite.VegaDegree.{name}.physical_halves
"""

def verified():
    data=json.loads(TABLE.read_bytes())
    proof_directory=OUT/"lean_suite"
    def archived(name):
        p=proof_directory/"receipts"/(name+".json")
        r=json.loads(p.read_bytes())
        assert r["threads"]==1 and r["seconds"]<60 and "version 4.21.0," in r["version"]
        assert sha256((proof_directory/(name+".lean")).read_bytes()).hexdigest()==r["source"]
        assert sha256((proof_directory/(name+".olean")).read_bytes()).hexdigest()==r["olean"]
        for dep,expected in r['local_import_sha256'].items():
            assert sha256((proof_directory/(dep+'.olean')).read_bytes()).hexdigest()==expected,(name,dep)
        return r
    analytic={}
    for name,decs in [("Main_VegaDegree",["physical_polar_mixture","larger_template_excluded"]),("Main_VegaDegreeInteger",["integral_polar","table_physical"]),("Main_VegaDegreeClip",["one_negative_clip"]),("Main_VegaDegreeSimplex",["degree_simplex"]),
                      ("Main_VegaDegreeBarycentric",["simplex_from_integers"]),
                      ("Main_VegaDegreeConvex",["coalesce","clip_representations"]),
                      ("Main_VegaDegreeCutsInteger",["finite_cut","finite_segments"]),
                      ("Main_VegaDegreeRounding",["round_uniform"]),
                      ("Main_VegaDegreeTemplates",["template_symmetric","parameter_two"]),
                      ("Main_VegaDegreeTransfer",["projected_floor","sparse_subgraph"]),
                      ("Main_VegaDegreeCriterion",["minimum_degree_sparse"])]:
        r=archived(name)
        assert all(t in r["output"] for t in decs) and "Lean.ofReduceBool" not in r["output"]
        analytic[name]=dict(source=r["source"],object=r["olean"],declarations=decs)
    rs=[]
    for j,key in enumerate(NAMES):
        m="Main_VegaDegree"+key

        r=archived(m)
        native="Lean.ofReduceBool" in r["output"]
        assert (proof_directory/(m+".lean")).read_bytes()==source(j,not native).encode()
        assert r["local_import_sha256"]=={"Main_VegaDegreeInteger":analytic["Main_VegaDegreeInteger"]["object"]}
        assert all("SparseHalfSuite.VegaDegree."+key+"."+t in r["output"] for t in ("all_polar_rows","physical_halves"))
        rs.append(dict(name=m,source=r["source"],object=r["olean"],seconds=r["seconds"],native=native,
                 order=len(data[j]["labels"]),labels=data[j]["labels"],polar_pairs=len(data[j]["vertices"])**2,
                 normalized_bound=data[j]["polar_bound"],declaration="SparseHalfSuite.VegaDegree."+key+".physical_halves"))
    from catalogue_degree_hulls import build as hulls
    from catalogue_degree_simplexes import source as simplex_source
    from catalogue_degree_clip_tables import source as clipped_source
    assert hulls()==json.loads((OUT/"build/catalogue-degree-hulls.json").read_bytes())
    for i,name in enumerate(NAMES):
        for mod,gen in [("Main_VegaDegreeDomain"+name,simplex_source)]+([("Main_VegaDegreeCover"+name,clipped_source)] if i>=2 else []):
            r=archived(mod)
            assert (proof_directory/(mod+".lean")).read_bytes()==gen(i).encode()
            declarations=["real_simplex"] if "Domain" in mod else []
            if i<2 or "Cover" in mod: declarations.append("all_degree_weights")
            assert all("SparseHalfSuite.VegaDegree."+name+"."+n+"'" in r["output"] for n in declarations)
            assert "Lean.ofReduceBool" not in r["output"]
            analytic[mod]=dict(source=r["source"],object=r["olean"],declarations=declarations)
    assert sum(x["polar_pairs"] for x in rs)==2338 and not any(x["native"] for x in rs)
    assert archived("Main_VegaDegreeCriterion")["local_import_sha256"]=={"Main_VegaDegreeTransfer":analytic["Main_VegaDegreeTransfer"]["object"]}
    return dict(analytic=analytic,tables=rs,verified_ordered_polars=2338,
                total_ordered_polars=2338,all_inputs_sha256=sha256(TABLE.read_bytes()).hexdigest(),
                complete_ordinary_criterion=True,winning_declaration="SparseHalfSuite.VegaDegree.minimum_degree_sparse",
                external_inputs=["MaximalClassification","VegaRegularizers","AndrasfaiSparse"],
                statement="Uniform finite simple triangle-free graphs of every order n with 13n ≤ 38 deg(v) for every vertex admit a set of floor(n/2) vertices spanning at most n²/50 edges.",
                degree_interpreted_as="The degree counts the true entries of each row. Twice the spanned edge count is the sum of the oriented adjacency entries among selected vertices.")


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("index",type=int,choices=range(4))
    parser.add_argument("--native",action="store_true")
    parser.add_argument("--install",action="store_true")
    a=parser.parse_args()
    file=(OUT/"lean_suite"/("Main_VegaDegree"+NAMES[a.index]+".lean") if a.install else
          OUT/"build"/("catalogue-vega-"+NAMES[a.index]+".lean"))
    file.write_text(source(a.index,not a.native),"utf-8",newline="\n")
    print(file.name,sha256(file.read_bytes()).hexdigest())
