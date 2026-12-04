import ResidueCuts
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open GlobalDensityBridge
noncomputable section
noncomputable abbrev ra : ℝ := 18421/520525
noncomputable abbrev rd : ℝ := 600/20821
noncomputable abbrev sa : ℝ := 49741/943525
noncomputable abbrev sd : ℝ := -1200/37741

theorem affine_residue_prices {c z:ℝ} (raw:c≤z/4) (bcl:c≤2/47) (nbr:c≤z/2-z^2)
    (tail:(z≤1243/5000 ∨ 3197/10000≤z)→c≤1/25) : c≤ra+rd*z ∧ c≤sa+sd*z := by
  constructor
  · by_cases lo:z≤4/25
    · dsimp [ra,rd];linarith only [raw,lo]
    by_cases central:z≤1243/5000
    · dsimp [ra,rd];linarith only [tail (Or.inl central),lo]
    · dsimp [ra,rd];linarith only [bcl,central]
  · by_cases lo:z≤3197/10000
    · dsimp [sa,sd];linarith only [bcl,lo]
    by_cases mid:z≤2/5
    · dsimp [sa,sd];linarith only [tail (Or.inr (le_of_not_ge lo)),mid]
    · dsimp [sa,sd];nlinarith only [nbr,sq_nonneg (z-2/5),mid]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem cut_homogeneous (A:M I) (w:V I) (r:ℝ) (S:Finset I) :
    insideCost A (fun v=>r*w v) S=r^2*insideCost A w S := by
  have side (U:Finset I): shore (fun v=>r*w v) U = fun v=>r*shore w U v := by
    funext v;by_cases h:v∈U <;> simp [shore,h]
  simp only [insideCost,side,energy,R4Rounding.costScale,mul_add]

/-- The submeasure may be supported on a proper set and may have zero total mass. -/
theorem submeasure_residue_prices (A:M I) (tr:R4Sphere.TF A) (W:V I) (nn:∀ v,0≤W v)
    (pa:R4Rounding.LargeCut (2/47)) (bc:PrintedBCL) :
    let r:=∑ v,W v
    let e:=energy A W
    ∃ (S:Finset I), (∀ Z,insideCost A W S ≤ insideCost A W Z) ∧
      insideCost A W S≤ra*r^2+2*rd*e ∧ insideCost A W S≤sa*r^2+2*sd*e := by
  intro r e
  have rn:0≤r := sum_nonneg (fun v _=>nn v)
  rcases rn.eq_or_lt with r0|rp
  · have zero (v:I):W v=0 := by
      have up:W v≤r := single_le_sum (fun j _=>nn j) (mem_univ v)
      exact le_antisymm (r0 ▸ up) (nn v)
    have wz:W=(fun _=>0) := funext zero
    have eq:W=(fun v=>0*W v) := by funext v;simp [zero]
    have cc (Z:Finset I):insideCost A W Z=0 := by
      calc _=insideCost A (fun v=>0*W v) Z := congrArg (fun u=>insideCost A u Z) eq
           _=0:=by rw [cut_homogeneous];ring
    have ez:e=0 := by
      change R4Rounding.cost A W=0
      calc _=R4Rounding.cost A (fun v=>0*W v) := congrArg _ eq
           _=0:=by rw [R4Rounding.costScale];ring
    exact ⟨∅,fun Z=>by rw [cc,cc],by rw [cc,←r0,ez];norm_num,by rw [cc,←r0,ez];norm_num⟩
  let ν v:=W v/r
  have hw:capacities ν := ⟨fun v=>div_nonneg (nn v) rp.le,by
    simp only [ν,div_eq_mul_inv,←sum_mul];exact mul_inv_cancel₀ rp.ne'⟩
  have split:W=(fun v=>r*ν v) := by funext v;dsimp [ν];field_simp
  have bill (U:Finset I):insideCost A W U=r^2*insideCost A ν U := by
    calc _=insideCost A (fun v=>r*ν v) U := congrArg (fun u=>insideCost A u U) split
         _=_:=cut_homogeneous _ _ _ _
  have eb:e=r^2*energy A ν := by
    calc _=R4Rounding.cost A (fun v=>r*ν v) := congrArg _ split
         _=_:=R4Rounding.costScale _ _ _
  obtain ⟨S,mi,m,g,_,star,tail⟩:=local_minimum_prices A tr ν hw pa bc
  obtain ⟨L,R⟩:=affine_residue_prices g m star tail
  refine ⟨S,fun Z=>by rw [bill,bill];exact mul_le_mul_of_nonneg_left (mi Z) (sq_nonneg r),?_,?_⟩
  · rw [bill,eb];nlinarith only [mul_le_mul_of_nonneg_left L (sq_nonneg r)]
  · rw [bill,eb];nlinarith only [mul_le_mul_of_nonneg_left R (sq_nonneg r)]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.submeasure_residue_prices
