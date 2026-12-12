import Selection.Columns

namespace L128.Selection
open Erdos128 L128.Universal.Fill
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset Set

theorem closed (G : SimpleGraph V) (j : ℕ) : IsClosed (balanced G j) := by
  have mass : IsClosed {F : Fin j→V→ℝ | ∀ r, ∑ x,F r x=1/(j:ℝ)} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter (fun r=>
      isClosed_eq (totalMass_continuous.comp (continuous_apply r)) continuous_const)
  have pay : IsClosed {F : Fin j→V→ℝ | (∑ r,energy G (F r))≤1/(4*(j:ℝ)^2)} := by
    apply isClosed_le _ continuous_const
    exact continuous_finset_sum _ (fun r _ => (energy_continuous G).comp (continuous_apply r))
  have small : IsCompact (assignments G j):=
    isCompact_Icc.inter_right (mass.inter pay)
  have cont : Continuous (collapse : (Fin j→V→ℝ)→V→ℝ) :=
    continuous_pi (fun x=>continuous_finset_sum _ (fun r _=>(continuous_apply x).comp (continuous_apply r)))
  exact (small.image cont).isClosed

def scaled (x : V→ℝ) (v : V) := x v/max (∑ i,x i) (1/2)

theorem rational_scaled (bcl : Partitions.{u}) (tf : TriangleFree G)
    {j : ℕ} (hj : j=2 ∨ j=3) (q : V→ℚ) (hq : ∀ i,0≤q i)
    (live : 1/2<(∑ i,(q i:ℝ))) :
    scaled (fun i=>(q i:ℝ))∈balanced G j := by
  obtain ⟨N,hn,k,eq⟩:=rational_common_multiplicities q hq
  have hn' : 0<(N:ℝ):=by exact_mod_cast hn
  have eq' (v) : (q v:ℝ)=(k v:ℝ)/N:=by rw [eq];push_cast;rfl
  have m : (∑ i,(q i:ℝ))=(multiplicityMass k:ℝ)/N:=by
    simp only [eq',multiplicityMass,Nat.cast_sum,Finset.sum_div]
  have pos : 0<multiplicityMass k:=by
    have d : 0<(multiplicityMass k:ℝ)/N:=m ▸ (by linarith : 0<(∑ i,(q i:ℝ)))
    exact_mod_cast (div_pos_iff_of_pos_right hn').mp d
  have same : scaled (fun i=>(q i:ℝ))=multiplicityWeights k:=by
    funext x
    unfold scaled multiplicityWeights
    change (q x:ℝ)/max (∑ i,(q i:ℝ)) (1/2)=_
    rw [max_eq_left live.le,m,eq']
    exact div_div_div_cancel_right₀ hn'.ne' _ _
  rw [same]
  exact rational_columns bcl tf hj k pos

theorem real_columns (bcl : Partitions.{u}) (tf : TriangleFree G)
    {j : ℕ} (hj : j=2 ∨ j=3) (hw : Normalized H) : H∈balanced G j := by
  let clip (x : V→ℝ) (v : V):=|x v|
  have absCont : Continuous clip:=continuous_pi (fun v=>(continuous_apply v).abs)
  have scalCont : Continuous (scaled (V:=V)):=by
    apply continuous_pi
    intro v
    exact (continuous_apply _).div (totalMass_continuous.max continuous_const)
      (fun x=>(lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right _ _)).ne')
  let good:={x : V→ℝ | (∑ i,clip x i)≤1/2 ∨ scaled (clip x)∈balanced G j}
  have closedGood : IsClosed good:=
    (isClosed_le (totalMass_continuous.comp absCont) continuous_const).union
      ((closed G j).preimage (scalCont.comp absCont))
  have dense : DenseRange (fun q : V→ℚ=>fun v=>(q v:ℝ)):=
    DenseRange.piMap (fun _=>rational_cast_dense)
  have each (q : V→ℚ) : (fun v=>(q v:ℝ))∈good:=by
    change (∑ i,clip (fun v=>(q v:ℝ)) i)≤1/2 ∨ scaled (clip (fun v=>(q v:ℝ)))∈balanced G j
    apply or_iff_not_imp_left.mpr
    intro high
    apply lt_of_not_ge at high
    have eq : clip (fun v=>(q v:ℝ))=fun v=>((|q v|:ℚ):ℝ):=by
      funext v
      exact (Rat.cast_abs _).symm
    rw [eq] at high ⊢
    exact rational_scaled bcl tf hj _ (fun _=>abs_nonneg _) high
  have accepted : H∈good:=dense.induction_on H closedGood each
  have untouched : clip H=H:=funext fun i=>abs_of_nonneg (hw.1 i)
  have same : scaled H=H:=by
    funext v
    unfold scaled
    rw [hw.2,max_eq_left (by norm_num),div_one]
  change (∑ i,clip H i)≤1/2 ∨ scaled (clip H)∈balanced G j at accepted
  rw [untouched,hw.2,same] at accepted
  exact accepted.resolve_left (by norm_num)

end
end L128.Selection
#print axioms L128.Selection.closed
#print axioms L128.Selection.rational_scaled
#print axioms L128.Selection.real_columns
