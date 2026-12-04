"""Connect the 256 integer alternatives to real laws and a finite support classification."""
import json
from third_catalogue import SUITE, member
from third_colour_tables import fs

def render():
    rows=json.loads(member("counterexample-r13-h11-support-certificates.json"))["records"]
    viable=[row["mask"] for row in rows if row["kind"]=="positive_primal"]
    ns="SparseHalfSuite.ChvatalModel.Supports"
    def module(imports,lines,lemmas):
        return "\n".join([*("import "+s for s in imports),"open Finset R3Spectral","namespace "+ns,"noncomputable section","",
                          *lines,"","end","end "+ns,*("#print axioms "+ns+"."+s for s in lemmas)])+"\n"
    base=["def viable : Finset ℕ := "+fs(viable),
          "def Realizes (S : Finset (Fin 20)) : Prop :=",
          "  ∃ w : V (Fin 20),capacities w ∧ (∀ i,i∈S ↔ 0<w i) ∧ ∀ i∈S,1/3≤row (massMatrix graph) w i","",
          "theorem primal_iff {m : ℕ} {z : Fin 20→ℕ} (h : StrictFeasible graph (active m) z) (v : m∈viable) :",
          "    Realizes (active m) ↔ m∈viable := ⟨fun _=>v,fun _=>positive_primal_realizes graph _ z h⟩","",
          "theorem dual_iff {m : ℕ} {z : Fin 20→ℕ} (h : StrictDeficit graph (active m) z) (v : m∉viable) :",
          "    Realizes (active m) ↔ m∈viable := by",
          "  constructor","  · rintro ⟨w,law,support,low⟩",
          "    exact (strict_deficit_excludes graph graph_symmetry _ z h w law support low).elim","  · exact fun a=>(v a).elim"]
    result={"Rigidity_SupportTests":module(["Rigidity_SupportEncoding"],base,["primal_iff","dual_iff"])}
    for g0 in range(0,32,4):
        groups=range(g0,g0+4)
        ls=[];names=[]
        for g in groups:
            name=f"support_group_{g}"
            names.append(name)
            ls.extend([f"theorem {name} (k : Fin 8) : Realizes (active ({8*g}+k.val)) ↔ {8*g}+k.val∈viable := by","  fin_cases k"])
            for index in range(8*g,8*g+8):
                kind="primal" if index in viable else "dual"
                ls.append(f"  · exact {kind}_iff Batch{g:02}.mask{index} (by decide +kernel)")
            ls.append("")
        result[f"Rigidity_SupportLaws{g0//4:02}"]=module(["Rigidity_SupportTests",*(f"Rigidity_SupportTable{k:02}" for k in groups)],ls,names)
    lines=["theorem active_realizes (m : Fin 256) : Realizes (active m.val) ↔ m.val∈viable := by",
           "  let g : Fin 32:=⟨m.val/8,by have :=m.isLt;omega⟩",
           "  let k : Fin 8:=⟨m.val%8,Nat.mod_lt _ (by decide)⟩",
           "  have value : 8*g.val+k.val=m.val := by dsimp [g,k];omega",
           "  rw [←value]",
           "  have branch (i : Fin 32) : Realizes (active (8*i.val+k.val)) ↔ 8*i.val+k.val∈viable := by",
           "    fin_cases i",*(f"    · exact support_group_{i} k" for i in range(32)),"  exact branch g","",
           "theorem support_classification (S : Finset (Fin 20)) (core : canonical⊆S) :",
           "    Realizes S ↔ ∃ m : Fin 256,m.val∈viable ∧ active m.val=S := by",
           "  constructor","  · intro law;obtain ⟨m,e⟩:=represents_support S core",
           "    exact ⟨m,(active_realizes m).mp (e.symm ▸ law),e⟩",
           "  · rintro ⟨m,vm,rfl⟩;exact (active_realizes m).mpr vm","",
           "theorem viable_card : viable.card=23 := by decide +kernel"]
    result["Rigidity_SupportAccepted"]=module([f"Rigidity_SupportLaws{i:02}" for i in range(8)],lines,
                                             ["active_realizes","support_classification","viable_card"])
    return result

if __name__=="__main__":
    for name,src in render().items():
        (SUITE/"lean_suite"/(name+".lean")).write_text(src,encoding="utf-8",newline="\n")
