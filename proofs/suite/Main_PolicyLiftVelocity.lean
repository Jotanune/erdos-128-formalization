import Main_PolicyFaceState
import Main_PolicyAcceptedTangent
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def labelAt (U : Array ℕ) (k : Fin U.size) := U[k.val]
def liftDirection (U : Array ℕ) (h : V (Fin U.size)) (i : ℕ) :=
  ∑ k,if labelAt U k=i then h k else 0

theorem label_injective (U : Array ℕ) (nd : U.toList.Nodup) : Function.Injective (labelAt U) := by
  intro i j eq
  have inj := List.nodup_iff_injective_get.mp nd
  exact inj (show U.toList.get i=U.toList.get j from eq)

theorem lift_active (U : Array ℕ) (nd : U.toList.Nodup) (h : V (Fin U.size)) (k : Fin U.size) :
    liftDirection U h (labelAt U k)=h k := by
  unfold liftDirection
  simp only [(label_injective U nd).eq_iff]
  simp

theorem lift_inactive (U : Array ℕ) (h : V (Fin U.size)) {i : ℕ} (unused : i∉U.toList) :
    liftDirection U h i=0 := by
  apply sum_eq_zero;intro k _
  have no : labelAt U k≠i := fun eq=>unused (eq ▸ List.getElem_mem (l:=U.toList) (by exact k.isLt))
  simp [no]

theorem lift_charge (g : Graph) (U : Array ℕ) (h : V (Fin U.size))
    (valid : ∀ k,labelAt U k<g.units.size) :
    (∑ i : Fin g.units.size,liftDirection U h i.val)=∑ j,h j := by
  unfold liftDirection;rw [Finset.sum_comm]
  apply sum_congr rfl;intro k _
  let site : Fin g.units.size:=⟨labelAt U k,valid k⟩
  have eq (i : Fin g.units.size) : labelAt U k=i.val ↔ i=site := by
    constructor
    · exact fun h=>Fin.ext h.symm
    · rintro rfl;exact rfl
  simp only [eq];simp

theorem opposite_boxes {n : ℕ} (v : Vec) (d : V (Fin n)) (read : VecTruth v d) :
    VecTruth (v.map Box.neg) (fun i=>-(d i)) := by
  refine ⟨by simpa using read.1,?_⟩
  intro i;have h : i.val<v.size := read.1.symm ▸ i.isLt
  rw [mapped_entry _ _ _ h]
  simpa only [SpectralReplay.get,getElem?_pos v i.val h,Option.getD_some] using negated (read.2 i)

theorem reverse_index {n m : ℕ} (eq : n=m) {a : Vec} {v : V (Fin m)} (ok : VecTruth a v) :
    VecTruth a (resizeV eq.symm v) := resize_vector eq.symm ok

theorem resize_sum {n m : ℕ} (eq : n=m) (x : V (Fin n)) : (∑ i,resizeV eq x i)=∑ i,x i := by
  subst m;rfl
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.label_injective
#print axioms SparseHalfSuite.ReplayBounds.lift_active
#print axioms SparseHalfSuite.ReplayBounds.lift_inactive
#print axioms SparseHalfSuite.ReplayBounds.lift_charge
#print axioms SparseHalfSuite.ReplayBounds.opposite_boxes
#print axioms SparseHalfSuite.ReplayBounds.reverse_index
#print axioms SparseHalfSuite.ReplayBounds.resize_sum

