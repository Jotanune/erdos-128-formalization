import Rigidity_PairedBound
import Rigidity_Tetra5Capacity
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Tet45
open SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

open Minimum

def fromFace : Fin 14→Fin 16 := ![0,1,2,3,4,5,6,7,9,11,12,13,14,15]

theorem face_data : (∀ i j,Tet5.E i j=E (fromFace i) (fromFace j)) ∧
    ∀ k : Fin 4,k≠3 → ∀ j : Fin 16,(∑ i,if fromFace i=j then Tet5.root k i else 0)=root k j := by decide +kernel

theorem face_push (q : V (Fin 4)) (z : q 3=0) : push fromFace (mix q (realCorners Tet5.root))=weights q := by
  funext j
  have commute (i : Fin 14) : (if fromFace i=j then mix q (realCorners Tet5.root) i else 0)=
      ∑ k,q k*(if fromFace i=j then (Tet5.root k i:ℝ) else 0) := by by_cases h:fromFace i=j <;> simp [h,mix,realCorners]
  unfold push;simp_rw [commute];rw [Finset.sum_comm];simp_rw [←mul_sum]
  change (∑ k,q k*(∑ i,if fromFace i=j then (Tet5.root k i:ℝ) else 0))=∑ k,q k*(root k j:ℝ)
  apply sum_congr rfl;intro k _;by_cases h:k=3
  · subst k;simp [z]
  · have eq:=congrArg (fun a : ℚ=>(a:ℝ)) (face_data.2 k h j)
    push_cast at eq;congr 1;convert eq using 1;apply sum_congr rfl;intro i _;by_cases a:fromFace i=j <;> simp [a]

theorem face_orbit : OrbitBound 5 (17/864) := by
  apply labelled_bound Tet5.label Tet5.E Tet5.adjacency.1 Tet5.adjacency.2.1 Tet5.adjacency.2.2.1
  intro w law low;obtain ⟨prob,eq⟩:=Tet5.parameterize w law low
  let q:=Tet5.coord w
  have z : q 3=0 := by change 6*(0:ℝ)=0;ring
  have pushed : push fromFace w=weights q := by rw [←eq];exact face_push q z
  have adj : massMatrix Tet5.E=(fun i j=>massMatrix E (fromFace i) (fromFace j)) := by
    funext i j;unfold massMatrix;rw [face_data.1]
  rw [adj,ParityModel.complete_pullback fromFace _ law,pushed];exact paired_tetrahedron q prob

end
end SparseHalfSuite.ChvatalModel.Supports.Tet45
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.face_data
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.face_push
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.face_orbit
