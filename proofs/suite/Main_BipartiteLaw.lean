import Main_Median
open Finset R3Spectral
namespace SparseHalfSuite.BipartiteLaw
noncomputable section
variable {I Ω : Type} [Fintype I] [DecidableEq I]

def crossGraph (s : Finset I) : M I :=
  fun i j=>if (i∈s ∧ j∉s) ∨ (i∉s ∧ j∈s) then 1 else 0

theorem deterministic (s : Finset I) (f : V I) :
    energy (crossGraph s) f=(∑ i∈s,f i)*(∑ i∈sᶜ,f i) := by
  have inside i (hi : i∈s) : row (crossGraph s) f i=∑ j∈sᶜ,f j := by
    simp [row,crossGraph,hi,ite_mul,←Finset.mem_compl,Finset.sum_ite_mem]
  have outside i (hi : i∉s) : row (crossGraph s) f i=∑ j∈s,f j := by
    simp [row,crossGraph,hi,ite_mul,Finset.sum_ite_mem]
  have full : (∑ i∈s,f i*row (crossGraph s) f i)+(∑ i∈sᶜ,f i*row (crossGraph s) f i)=
      form (crossGraph s) f f := Finset.sum_add_sum_compl _ _
  rw [energy,R4Rounding.cost,←full,Finset.sum_congr rfl (fun i hi=>congrArg (f i*·) (inside i hi)),
    Finset.sum_congr (s₁:=sᶜ) rfl (fun i hi=>congrArg (f i*·) (outside i (mem_compl.mp hi))),←sum_mul,←sum_mul];ring

/-- F can be the space of bounded measurable random variables of any probability
law. Its positive linear integral is only applied to the coordinate occupancies
and their energy; no independence or finiteness of the outcome space is assumed. -/
theorem centered_floor (s : Finset I) (w : V I) (F : Submodule ℝ (Ω→ℝ))
    (expect : F→ₗ[ℝ]ℝ) (positive : ∀ u : F,(∀ ω,0≤(u.val ω)) → 0≤expect u)
    (coord : I→F) (half : ∀ ω,(fun i=>(coord i).val ω)∈halves w)
    (centered : ∀ i,expect (coord i)=w i/2) (cost : F)
    (pay : ∀ ω,cost.val ω=energy (crossGraph s) (fun i=>(coord i).val ω)) :
    let b := ∑ i∈s,w i
    b*(1/2-b)/2≤expect cost := by
  classical
  let b := ∑ i∈s,w i
  let X : F := ∑ i∈s,coord i
  have xval ω : X.val ω=∑ i∈s,(coord i).val ω := by simp [X,Submodule.coe_sum,Finset.sum_apply]
  have avg : expect X=b/2 := by simp [X,b,map_sum,centered,div_eq_mul_inv,←sum_mul]
  have residual (ω : Ω) : 0≤(cost-(1/2-b) • X : F).val ω := by
    let x := ∑ i∈s,(coord i).val ω
    have mass := (half ω).2
    have total := Finset.sum_add_sum_compl s (fun i=>(coord i).val ω)
    have rest : (∑ i∈sᶜ,(coord i).val ω)=1/2-x := by dsimp [x];linarith
    have x0 : 0≤x := sum_nonneg (fun i _=>((half ω).1 i).1)
    have xb : x≤b := sum_le_sum (fun i _=>((half ω).1 i).2)
    change 0≤cost.val ω-(1/2-b)*X.val ω
    rw [pay,deterministic,xval,rest]
    change 0≤x*(1/2-x)-(1/2-b)*x
    nlinarith only [mul_nonneg x0 (sub_nonneg.mpr xb)]
  have low := positive _ residual
  rw [map_sub,map_smul,avg] at low
  change 0≤expect cost-(1/2-b)*(b/2) at low
  change b*(1/2-b)/2≤_
  linarith

end
end SparseHalfSuite.BipartiteLaw
#print axioms SparseHalfSuite.BipartiteLaw.deterministic
#print axioms SparseHalfSuite.BipartiteLaw.centered_floor
