"""Lift each of the eight archived Chvátal charts to the actual indexed occurrences."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json
from third_catalogue import graphs, PACKS, SUITE


def render(annex=False):
    models = graphs()
    adj,patterns = models[2]
    targets = models[11][0]
    canonical = [patterns.index(tuple(row)) for row in adj]
    with ZipFile(PACKS/"lote-0034.zip") as archive:
        raw = archive.read("counterexample-r33-h2-exclusive-block-reduction.json")
    assert sha256(raw).hexdigest()=="be98cee03793b677e7a01b7eaedce9ec7728282860d8aa1f88e0194ba4151d8a"
    records = json.loads(raw)["active_quotients"]
    namespace = "SparseHalfSuite.Graphon.SecondOccurrence"
    src=["import Rigidity_SecondExclusiveFrame","open Finset","namespace "+namespace]
    rows, selections = [], []
    for rec in records:
        x,y = rec["active_pair"]
        row = []
        for typ,side in rec["ordered_classes"]:
            if typ==x: spec = (1,0)
            elif typ==y: spec = (1,1)
            elif typ==20: spec = (1,2)
            else:
                ids=[i for i in range(12) if canonical[i]==typ]
                if side: ids=[i for i in ids if i in patterns[x if side=="X" else y]]
                assert ids
                spec=(0,ids[0])
            row.append(spec)
        mapping=rec["map_to_Chvatal"]
        row=[row[mapping.index(i)] for i in range(12)]
        def incident(u,v):
            if u[0]==0 and v[0]==0:return v[1] in adj[u[1]]
            if u[0]==1 and v[0]==0:return incident(v,u)
            if u[0]==0:return u[1] in patterns[(x,y,20)[v[1]]]
            return {u[1],v[1]}=={0,1}
        assert all(incident(row[i],row[j])==(j in targets[i]) for i in range(12) for j in range(12))
        selections.append({"edge_classes":[x,y],"chart":[["extra" if b else "occurrence",j] for b,j in row]})
        rows.append("!["+ ",".join((".inr " if b else ".inl ")+str(j) for b,j in row)+"]")
    assert len(rows)==8
    if annex:
        receipt = (SUITE.parent/"Checkpoint1/04_AUDITORIA/repeticion_grotzsch/erdos128/weighted_r2_h2_none_konig_h11_r35_result.json").read_bytes()
        assert sha256(receipt).hexdigest()=="12b5aacc318fe8bcd68818e755856e50f2b84e9757b44ec63fe781026052837a"
        data=json.loads(receipt)
        charts=[]
        for choice in data["witnesses"]:
            a=choice["adjacency"]
            f=choice["map_to_catalogue_H11"]
            assert sorted(f)==list(range(12)) and all((j in a[i])==(f[j] in targets[f[i]]) for i in range(12) for j in range(12))
            charts.append({"choices":choice["hub_signature"],"adjacencies":a,"map_to_chvatal":f})
        return {"indexing":"All indices start at zero. Traces are listed in lexicographic order.",
                "occurrence_adjacencies":adj,"traces":list(map(list,patterns)),"chvatal_adjacencies":targets,
                "exclusive_charts":selections,"extra_vertices":["left endpoint","right endpoint","common neighbour of occurrences 3 and 7"],
                "residual_witness_order":data["witness_order"],"residual_charts":charts}
    src += ["def exclusiveChart : Fin 8→Fin 12→ExtraSite:=!["+",\n".join(rows)+"]",
            "def validChart (k : Fin 8) : Prop:=∀ i j,j∈ChvatalModel.near i ↔ linked k (exclusiveChart k i) (exclusiveChart k j)=true",
            "instance (k) : Decidable (validChart k) := by unfold validChart;infer_instance"]
    for k in range(8):
        src.append(f"theorem verify{k} : validChart {k} := by decide +kernel")
    src+=["theorem exclusive_charts (k : Fin 8) : validChart k := by","  fin_cases k"]
    src.extend(f"  · exact verify{k}" for k in range(8))
    src+=["end "+namespace]+["#print axioms "+namespace+"."+n for n in [*(f"verify{i}" for i in range(8)),"exclusive_charts"]]
    return {"Rigidity_SecondExclusiveCharts":"\n".join(src)+"\n"}


if __name__=="__main__":
    for lang in ("en","es"):
        path=SUITE/"companions/companion_02_rigidity"/lang/"anc/second-patterns.json"
        path.write_text(json.dumps(render(annex=True),ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    for name,src in render().items():
        (SUITE/"lean_suite"/(name+".lean")).write_text(src,encoding="utf-8",newline="\n")

