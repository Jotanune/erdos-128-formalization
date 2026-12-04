import Rigidity_WindowClones

open Finset Filter Topology R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure Regular DegreeReduction
noncomputable section
variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Approximate all real cell masses simultaneously by even clone populations.
The strict margins keep the class-size and edit hypotheses of the finite theorem. -/
theorem real_edit_stability {H : M (Fin k)} {η : ℝ} (input : DiscreteEditAt H η)
    (E : I → I → Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (w : V I) (hw : capacities w) (c : I → Fin k) (sizes : ∀ a,|push c w a-1/(k:ℝ)| < η)
    (edits : energy (editMatrix (matrixOf E) c H) w < η) : beta (matrixOf E) w≤1/50 := by
  classical
  obtain ⟨p,hp,limit⟩ := R4Sphere.positiveRationalDensity w hw
  let i₀ : I := Classical.arbitrary I
  let v (n : ℕ) (i : I) := (p n i:ℝ)/(∑ j,(p n j:ℝ))
  have den (n : ℕ) : 0<∑ j,(p n j:ℝ) := lt_of_lt_of_le (by exact_mod_cast hp n i₀)
    (single_le_sum (fun j _=>Nat.cast_nonneg (p n j)) (mem_univ i₀))
  have cap (n) : capacities (v n) := by
    refine ⟨fun i=>div_nonneg (Nat.cast_nonneg _) (den n).le,?_⟩
    simp only [v,div_eq_mul_inv,←sum_mul,mul_inv_cancel₀ (den n).ne']
  have mass (a : Fin k) : Tendsto (fun n=>push c (v n) a) atTop (𝓝 (push c w a)) := by
    apply tendsto_finset_sum
    intro i _
    by_cases h : c i=a
    · simpa [h,v] using tendsto_pi_nhds.mp limit i
    · simp [h]
  have ok := Filter.eventually_all.mpr (fun a => (((mass a).sub_const (1/(k:ℝ))).abs.eventually_lt_const (sizes a)))
  have ed := ((energy_cont (editMatrix (matrixOf E) c H)).tendsto w).comp limit
  have ready := ed.eventually_lt_const edits
  let err (n : ℕ) := (∑ i,|v n i-w i|)/4
  have small : Tendsto err atTop (𝓝 0) := by
    have d i := ((tendsto_pi_nhds.mp limit i).sub (tendsto_const_nhds (x := w i))).abs
    simpa [err,v] using (tendsto_finset_sum univ (fun i _ => d i)).div_const 4
  have final : Tendsto (fun n => (1/50:ℝ)+err n) atTop (𝓝 (1/50:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/50:ℝ))).add small
  apply le_of_tendsto_of_tendsto tendsto_const_nhds final
  filter_upwards [ok,ready] with n size edit
  have double (i : I) : ((2*p n i:ℕ):ℝ)/(∑ j,((2*p n j:ℕ):ℝ))=v n i := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,←mul_sum,v];ring
  have ev : Even (∑ i,2*p n i) := by rw [←mul_sum];exact even_two_mul _
  have bound := edit_clones E sy ir tf c (fun i=>2*p n i) ⟨i₀,Nat.mul_pos (by decide) (hp n i₀)⟩ ev input
  dsimp only at bound
  simp_rw [double] at bound
  have B := bound (fun a => (size a).le) edit.le
  let A := matrixOf E
  have sym : symm A := by
    intro i j
    by_cases edge : E i j
    · simp [A,matrixOf,edge,sy edge]
    · have rev : ¬ E j i := fun h=>edge (sy h)
      simp [A,matrixOf,edge,rev]
  have L := beta_lipschitz sym (fun i j=>by unfold A matrixOf;split <;> norm_num)
    (fun i j=>by unfold A matrixOf;split <;> norm_num) (cap n) hw
  change |beta A (v n)-beta A w|≤err n at L
  change beta A (v n)≤_ at B
  change beta A w≤_
  linarith only [B,(abs_le.mp L).1]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.real_edit_stability

