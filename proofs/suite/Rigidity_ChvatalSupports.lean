import Rigidity_ChvatalCoreBound
import Rigidity_ChvatalLine27Hand
import Rigidity_ChvatalLine54Hand
import Rigidity_PairedFace
import Rigidity_Tetra9Certified
import Rigidity_Tetra13Certified
import Rigidity_SupportOrbits
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

theorem cost_all_supports (w : V (Fin 20)) (pw : capacities w) (positive : ∀ i∈canonical,0<w i)
    (low : ∀ i,0<w i → 1/3≤row (massMatrix graph) w i) : beta (massMatrix graph) w≤23/1152 := by
  let S:=univ.filter (fun i=>0<w i)
  have sup (i : Fin 20) : i∈S ↔ 0<w i := by simp [S]
  apply reduce_to_seven _ S (fun i hi=>(sup i).mpr (positive i hi)) w ⟨pw,sup,fun i hi=>low i ((sup i).mp hi)⟩
  intro m hm
  simp only [representatives,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro v h;exact (base_orbit v h).trans (by norm_num)
  · intro v h;exact (Tet45.face_orbit v h).trans (by norm_num)
  · exact Tet9.certified_orbit
  · exact Tet13.certified_orbit
  · intro v h;exact (Line27.orbit_cost v h).trans (by norm_num)
  · intro v h;exact (Tet45.paired_orbit v h).trans (by norm_num)
  · intro v h;exact (Line54.orbit_cost v h).trans (by norm_num)
end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.cost_all_supports
