import Rigidity_DominantPrice
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def linked (k l : Fin 5) : Prop := l=k+1 ∨ l=k+4
instance (k l : Fin 5) : Decidable (linked k l) := inferInstanceAs (Decidable (_ ∨ _))

theorem shared_class (k l : Fin 5) (incompatible : ¬ linked k l) :
    ∃ j,linked k j ∧ linked l j := by
  unfold linked at *
  by_cases a : l=k+2
  · exact ⟨k+1,Or.inl rfl,Or.inr (by omega)⟩
  · by_cases b : l=k+3
    · exact ⟨k+4,Or.inr rfl,Or.inl (by omega)⟩
    · have eq : k=l := by omega
      exact ⟨k+1,Or.inl rfl,Or.inl (by rw [eq])⟩

theorem single_holes (A : M I) (tf : R4Sphere.TF A) (a : Fin 5→V I) (a0 : ∀ i v,0≤a i v) (v : I) :
    holes (fun j=>row A (a j) v)≤missingCycle A a := by
  have bound t : row A (atom v) t≤1 := by
    have e : row A (atom v) t=A t v := by simp [row,atom,mul_ite]
    rw [e];rcases tf.entries t v with h|h <;> simp [h]
  have h := mean_holes A tf a (atom v) a0 (fun i=>by simp [atom];split <;> norm_num) bound
  simpa only [atom,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true] using h

theorem high_trace {s x : Fin 5→ℝ} {k : Fin 5} {m : ℝ}
    (bounds : ∀ j,x j≤s j) (high : labelPrice s k-labelPrice x k<m/2) :
    ∀ j,linked k j → s j-m/2<x j := by
  intro j hj
  unfold labelPrice at high
  rcases hj with rfl|rfl <;> linarith [bounds (k+4),bounds (k+1)]

omit [DecidableEq I] in
theorem high_nonedge (A : M I) (tf : R4Sphere.TF A) (a : Fin 5→V I) (a0 : ∀ i v,0≤a i v)
    (k : I→Fin 5) {s : ℝ} (minimum : ∀ j,s≤∑ v,a j v) (u v : I)
    (hu : labelPrice (fun j=>∑ t,a j t) (k u)-labelPrice (fun j=>row A (a j) u) (k u)<s/2)
    (hv : labelPrice (fun j=>∑ t,a j t) (k v)-labelPrice (fun j=>row A (a j) v) (k v)<s/2)
    (bad : ¬linked (k u) (k v)) : A u v=0 := by
  obtain ⟨j,ju,jv⟩ := shared_class _ _ bad
  have bu := high_trace (fun t=>(nonnegative_degree A tf _ (a0 t) u).2) hu j ju
  have bv := high_trace (fun t=>(nonnegative_degree A tf _ (a0 t) v).2) hv j jv
  rcases tf.entries u v with h|h
  · exact h
  · have limit := edge_mass A tf _ (a0 j) h
    linarith only [bu,bv,limit,minimum j]

theorem high_bill (x : Fin 5→ℝ) (x0 : ∀ i,0≤x i) (k : Fin 5) {s : ℝ}
    (high : ∀ j,linked k j → s/2≤x j) :
    s*((∑ j,x j)-labelPrice x k)≤2*holes x := by
  have mass := five_cycle_mass x k
  have cost := five_cycle_mass (fun i=>x i*x (i+1)) k
  have next (d : Fin 5) : k+d+1=k+(d+1) := add_assoc _ _ _
  simp only [next] at cost
  change x k*x (k+1)+x (k+1)*x (k+2)+x (k+2)*x (k+3)+x (k+3)*x (k+4)+x (k+4)*x (k+0)=holes x at cost
  simp only [add_zero] at cost
  have hp := high (k+1) (Or.inl rfl)
  have hq := high (k+4) (Or.inr rfl)
  rw [←mass,←cost];unfold labelPrice
  nlinarith only [mul_le_mul_of_nonneg_right hp (x0 k),mul_le_mul_of_nonneg_right hp (x0 (k+2)),
    mul_le_mul_of_nonneg_right hq (x0 (k+3)),mul_nonneg (x0 (k+4)) (x0 k),mul_nonneg (x0 (k+2)) (x0 (k+3))]
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.shared_class
#print axioms SparseHalfSuite.Deletion.single_holes
#print axioms SparseHalfSuite.Deletion.high_trace
#print axioms SparseHalfSuite.Deletion.high_nonedge
#print axioms SparseHalfSuite.Deletion.high_bill
