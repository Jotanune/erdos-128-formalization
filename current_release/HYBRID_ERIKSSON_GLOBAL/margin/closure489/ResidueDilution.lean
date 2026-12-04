import ResidueEnvelope
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open GlobalDensityBridge
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

private def iso (A:M I) : M (Option I)
  | some i,some j => A i j
  | _,_ => 0

omit [Fintype I] [DecidableEq I] in
private theorem isoTF (A:M I) (h:R4Sphere.TF A):R4Sphere.TF (iso A) := by
  constructor
  · intro i j;cases i <;> cases j <;> first | rfl | exact h.symmetry _ _
  · intro i j;cases i <;> cases j <;> first | exact Or.inl rfl | exact h.entries _ _
  · intro i;cases i <;> simp [iso,h.diagonal]
  · intro i j k;cases i <;> cases j <;> cases k <;> simp [iso,h.triangle]

omit [DecidableEq I] in
private theorem iso_energy (A:M I) (g:V (Option I)):
    energy (iso A) g = energy A (fun v=>g (some v)) := by
  simp [energy,R4Rounding.cost,form,row,Fintype.sum_option,iso]

private theorem iso_price (A:M I) (g:V (Option I)) (S:Finset (Option I)):
    insideCost (iso A) g S = insideCost A (fun v=>g (some v)) (univ.filter fun v=>some v∈S) := by
  unfold insideCost
  rw [iso_energy,iso_energy]
  congr 1 <;> congr 1 <;> funext v <;> by_cases k:some v∈S <;> simp [shore,k]

/-- Add one isolated atom to reach BCL's low-density endpoint exactly. -/
theorem dilute_to_low_tail (A:M I) (tr:R4Sphere.TF A) (w:V I) (hw:capacities w)
    (bc:PrintedBCL) (above:1243/5000≤2*energy A w) :
    ∃ S, insideCost A w S≤(200/1243)*(2*energy A w) := by
  let z:=2*energy A w
  have zp:0<z:=by change 1243/5000≤z at above;linarith
  let t:=Real.sqrt ((1243/5000)/z)
  have ts:t^2=(1243/5000)/z:=Real.sq_sqrt (div_nonneg (by norm_num) zp.le)
  have tn:0≤t:=Real.sqrt_nonneg _
  have fact:t^2*z=1243/5000 := by rw [ts,div_mul_cancel₀ _ zp.ne']
  have cap:(1243/5000:ℝ)/z≤1:= (div_le_one zp).mpr above
  have small:t≤1:=by nlinarith only [cap,ts,sq_nonneg (t-1)]
  let g:V (Option I):=fun a=>a.elim (1-t) (fun v=>t*w v)
  have gw:capacities g := by
    constructor
    · intro a;cases a with
      | none => exact sub_nonneg.mpr small
      | some v => exact mul_nonneg tn (hw.1 v)
    · simp [g,Fintype.sum_option,←mul_sum,hw.2]
  have eg:2*energy (iso A) g=1243/5000 := by
    rw [iso_energy];change 2*R4Rounding.cost A (fun v=>t*w v)=_
    rw [R4Rounding.costScale];change t^2*(2*energy A w)=1243/5000 at fact;linarith only [fact]
  obtain ⟨S,hs⟩:=low_closed_from_printed bc (iso A) (isoTF A tr) g gw (by rw [eg];norm_num)
  rw [iso_price] at hs
  change insideCost A (fun v=>t*w v) _≤1/25 at hs
  rw [cut_homogeneous] at hs
  refine ⟨univ.filter (fun v=>some v∈S),?_⟩
  have mult:=mul_le_mul_of_nonneg_right hs zp.le
  calc insideCost A w _= (5000/1243)*(t^2*z)*insideCost A w _ := by rw [fact];ring
       _ ≤ (200/1243)*z := by linarith only [mult]

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.dilute_to_low_tail

