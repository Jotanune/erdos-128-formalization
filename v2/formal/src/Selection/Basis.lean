import Selection.Transfer
import Universal.Filling

namespace L128.Selection
open Erdos128 L128.Universal.Fill
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset L128.Universal
variable {c d : ℝ} {μ : V→ℝ}

theorem finite_law {J : Type} [Fintype J] (π : J→ℝ) (F : J→V→ℝ)
    (hπ : Normalized π) (feasible : ∀ i,PhysicalPortion H a (F i))
    (mean : ∀ v,lawMean π (fun i=>F i v)=d*H v)
    (pay : lawMean π (fun i=>energy G (F i))≤c) :
    Model G H a d c := by
  let e : ULift.{u} J ≃ J:=Equiv.ulift
  have move (f : J→ℝ):=Equiv.sum_comp e f
  refine ⟨ULift.{u} J,inferInstance,π ∘ e,F ∘ e,⟨fun i=>hπ.1 _,(move π).trans hπ.2⟩,
    fun i=>feasible _,?_,?_⟩
  · intro v
    exact (move (fun i=>π i*F i v)).trans (mean v)
  · exact (move (fun i=>π i*energy G (F i))).trans_le pay

theorem normalized_law (bcl : Partitions.{u}) (tf : TriangleFree G)
    {j : ℕ} (hj : j=2 ∨ j=3) (hw : Normalized μ) :
    Model G μ (1/j) (1/j) (1/(4*(j:ℝ)^3)) := by
  obtain ⟨F,⟨box,weight,cost⟩,eq⟩:=real_columns bcl tf hj hw
  have hj' : 0<(j:ℝ):=by exact_mod_cast (show 0<j from by omega)
  have nn (r x) : 0≤F r x:=box.1 r x
  have same (x) : (∑ r,F r x)=μ x:=congrFun eq x
  apply finite_law (fun _ : Fin j=>1/(j:ℝ)) F
  · constructor
    · exact fun _=>by positivity
    · simp [hj'.ne']
  · intro r
    exact ⟨fun x=>⟨nn r x,
      (single_le_sum (f:=fun r=>F r x) (fun i _=>nn i x) (mem_univ r)).trans_eq (same _)⟩,
        weight r⟩
  · intro x
    unfold lawMean
    rw [←mul_sum,same]
  · unfold lawMean
    rw [←mul_sum]
    apply (mul_le_mul_of_nonneg_left cost (by positivity : 0≤1/(j:ℝ))).trans
    apply le_of_eq
    field_simp
    ring

theorem by_parts (bcl : Partitions.{u}) (tf : TriangleFree G)
    {j : ℕ} (hj : j=2 ∨ j=3) (hn : ∀ v,0≤H v) (hm : ∑ v,H v=M) (hp : 0<M) :
    Model G H (M/j) (1/j) (M^2/(4*(j:ℝ)^3)) := by
  have h:=(normalized_law bcl tf hj (unit_normalized hn hm hp)).scale hp.le
  simpa only [recover H hp,mul_one_div] using h

theorem half (bcl : Partitions.{u}) (tf : TriangleFree G)
    (hn : ∀ v,0≤H v) (hm : ∑ v,H v=M) (hp : 0<M) :
    Model G H (M/2) (1/2) (M^2/32) := by
  have h:=by_parts bcl tf (Or.inl rfl) hn hm hp
  norm_num at h
  exact h

theorem third (bcl : Partitions.{u}) (tf : TriangleFree G)
    (hn : ∀ v,0≤H v) (hm : ∑ v,H v=M) (hp : 0<M) :
    Model G H (M/3) (1/3) (M^2/108) := by
  have h:=by_parts bcl tf (Or.inr rfl) hn hm hp
  norm_num at h
  exact h

end
end L128.Selection
#print axioms L128.Selection.finite_law
#print axioms L128.Selection.normalized_law
#print axioms L128.Selection.by_parts
#print axioms L128.Selection.half
#print axioms L128.Selection.third
