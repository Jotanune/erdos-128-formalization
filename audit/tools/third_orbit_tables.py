"""Verify the permutations from the representatives and transfer their bounds to every support."""
import json
from third_catalogue import SUITE, member
from third_colour_tables import fs

def render():
    orbits=json.loads(member("h11_support_orbits_r13_result.json"))["orbits"]
    ns="SparseHalfSuite.ChvatalModel.Supports"
    def source(imports,group,body,lemmas):
        return "\n".join([*("import "+s for s in imports),"open Finset R3Spectral","namespace "+ns+group,"noncomputable section","",
                          *body,"","end","end "+ns+group,*("#print axioms "+ns+group+"."+s for s in lemmas)])+"\n"
    outputs={};transfers=[]
    def vec(x):return "!["+ ",".join(map(str,x))+"]"
    for idx,orb in enumerate(orbits):
        rep=orb["representative"];group=f".Orbit{idx}"
        body=[];lemmas=[]
        for m in orb["masks"]:
            mapping=orb["pattern_maps_from_representative"][str(m)]
            inv=[mapping.index(x) for x in range(20)]
            if m!=rep:
                body.extend([f"def f{m} : Fin 20→Fin 20 := {vec(mapping)}",f"def g{m} : Fin 20→Fin 20 := {vec(inv)}",
                             f"theorem map{m} : ValidMap {rep} {m} f{m} g{m} := by decide +kernel",""])
                lemmas.append(f"map{m}")
            transfers.append((m,rep,idx))
        body+=[f"theorem orbit_bound {{b : ℝ}} (h : OrbitBound {rep} b) : ∀ m∈({fs(orb['masks'])} : Finset ℕ),OrbitBound m b := by",
               "  intro m hm","  simp only [mem_insert,mem_singleton] at hm",
               "  rcases hm with "+"|".join("rfl" for _ in orb["masks"])]
        body.extend("  · exact h" if m==rep else f"  · exact orbit_transfer map{m} h" for m in orb["masks"])
        lemmas.append("orbit_bound")
        outputs[f"Rigidity_SupportOrbit{idx}"]=source(["Rigidity_SupportTransport"],group,body,lemmas)
    reps=[g["representative"] for g in orbits]
    body=[f"def representatives : Finset ℕ := {fs(reps)}","",
          "theorem reduce_to_seven {b : ℝ} (known : ∀ m∈representatives,OrbitBound m b)",
          "    (S : Finset (Fin 20)) (core : canonical⊆S) (w : V (Fin 20)) (law : Admissible S w) :",
          "    beta (massMatrix graph) w≤b := by",
          "  obtain ⟨m,vm,eq⟩:=(support_classification S core).mp ⟨w,law⟩",
          "  let m0:=m.val","  have vm0 : m0∈viable:=vm",
          "  have cases : "+" ∨ ".join(f"m0∈({fs(group['masks'])} : Finset ℕ)" for group in orbits)+" := by",
          "    revert vm0;clear_value m0",
          "    have cover : ∀ k∈viable,"+" ∨ ".join(f"k∈({fs(group['masks'])} : Finset ℕ)" for group in orbits)+" := by decide +kernel",
          "    exact cover m0",
          "  have proper : Admissible (active m0) w:=eq.symm ▸ law",
          "  rcases cases with "+"|".join("h" for _ in orbits)]
    body.extend(f"  · exact Orbit{i}.orbit_bound (known {r} (by decide)) m0 h w proper" for i,r in enumerate(reps))
    outputs["Rigidity_SupportOrbits"]=source(["Rigidity_SupportAccepted",*(f"Rigidity_SupportOrbit{i}" for i in range(len(orbits)))],"",body,["reduce_to_seven"])
    return outputs

if __name__=="__main__":
    for name,src in render().items():
        (SUITE/"lean_suite"/(name+".lean")).write_text(src,encoding="utf-8",newline="\n")
