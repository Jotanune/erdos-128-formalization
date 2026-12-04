import Main_CloneCompletion
open Finset Filter Topology R3Spectral
namespace SparseHalfSuite.DegreeReduction
open Minimum PathStructure Regular Cuts
noncomputable section

theorem completion_interior (input : DiscreteCompletion) {I : Type} [Fintype I] [DecidableEq I]
    (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (s : Finset I) (ind : Independent E s)
    (lower : 3/8<value w s) (upper : value w s≤1/2) :
    beta (matrixOf E) w≤value w s*(1/2-value w s)/2 := by
  classical
  by_cases endpt : value w s=1/2
  · have zero := large_independent hw s ind endpt.ge
    simpa only [endpt,sub_self,mul_zero,zero_div] using zero
  have ht : value w s<1/2 := lt_of_le_of_ne upper endpt
  have site : ∃ i,0<w i := by
    by_contra! h
    have z i := le_antisymm (h i) (hw.1 i)
    have b := hw.2;simp [z] at b
  obtain ⟨i0,_⟩ := site
  obtain ⟨p,hp,limit⟩ := R4Sphere.positiveRationalDensity w hw
  let v (n : ℕ) (i : I) := (p n i:ℝ)/(∑ j,(p n j:ℝ))
  have den (n : ℕ) : 0<∑ j,(p n j:ℝ) := lt_of_lt_of_le (by exact_mod_cast hp n i0)
    (single_le_sum (fun j _=>Nat.cast_nonneg (p n j)) (mem_univ i0))
  have cap (n : ℕ) : capacities (v n) := by
    refine ⟨fun i=>div_nonneg (Nat.cast_nonneg _) (den n).le,?_⟩
    simp only [v,div_eq_mul_inv,←sum_mul,mul_inv_cancel₀ (den n).ne']
  have valLim : Tendsto (fun n=>value (v n) s) atTop (𝓝 (value w s)) :=
    tendsto_finset_sum s (fun j _=>tendsto_pi_nhds.mp limit j)
  have lowerNear := valLim.eventually_const_lt lower
  have upperNear := valLim.eventually_lt_const ht
  let A := matrixOf E
  let error (n : ℕ) := (∑ i,|v n i-w i|)/4
  have errLim : Tendsto error atTop (𝓝 0) := by
    have diff (i : I) := ((tendsto_pi_nhds.mp limit i).sub (tendsto_const_nhds (x:=w i))).abs
    simpa [error,v] using (tendsto_finset_sum univ (fun i _=>diff i)).div_const 4
  have poly := (valLim.mul ((tendsto_const_nhds (x:=(1/2:ℝ))).sub valLim)).div_const 2
  have final : Tendsto (fun n=>value (v n) s*(1/2-value (v n) s)/2+error n)
      atTop (𝓝 (value w s*(1/2-value w s)/2)) := by simpa using poly.add errLim
  apply le_of_tendsto_of_tendsto tendsto_const_nhds final
  filter_upwards [lowerNear,upperNear] with n ln hn
  have double (i : I) : ((2*p n i:ℕ):ℝ)/(∑ j,((2*p n j:ℕ):ℝ))=v n i := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,←mul_sum,v];ring
  have evenN : Even (∑ i,2*p n i) := by rw [←mul_sum];exact even_two_mul _
  have bound := cloned_completion E sy ir tf (fun i=>2*p n i)
    ⟨i0,Nat.mul_pos (by decide) (hp n i0)⟩ evenN s ind input
  dsimp only at bound
  simp_rw [double] at bound
  have sym : symm A := by
    intro i j
    by_cases edge : E i j
    · simp [A,matrixOf,edge,sy edge]
    · have rev : ¬ E j i := fun h=>edge (sy h)
      simp [A,matrixOf,edge,rev]
  have l := beta_lipschitz sym (fun i j=>by unfold A matrixOf;split <;> norm_num)
    (fun i j=>by unfold A matrixOf;split <;> norm_num) (cap n) hw
  change |beta A (v n)-beta A w|≤error n at l
  have dist := (neg_abs_le (beta A (v n)-beta A w)).trans' (neg_le_neg l)
  have b := bound ln.le hn.le
  change beta A (v n)≤_ at b
  change beta A w≤_
  linarith only [b,dist]

theorem real_completion (input : DiscreteCompletion) : CompletionBound := by
  intro I _ _ E _ sy ir tf w hw s ind _ lower upper
  exact completion_interior input E sy ir tf hw s ind (by linarith) upper
end
end SparseHalfSuite.DegreeReduction
#print axioms SparseHalfSuite.DegreeReduction.completion_interior
#print axioms SparseHalfSuite.DegreeReduction.real_completion
