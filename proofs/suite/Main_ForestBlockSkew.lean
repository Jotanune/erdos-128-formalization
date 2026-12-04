import Main_ForestBlockLaw
import Main_ForestSkewInterval
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem block_skew_purchase (P : M X) (Q : Y→Y→Bool) (R : X→Y→Bool)
    (π : V X) (p : capacities π) (ν : V Y) (v : capacities ν)
    {x y T : ℝ} (xp : 0≤x) (yp : 1/2<y) (total : x+y=1) :
    let G i j := bit (Q i j)
    let A := blockGraph P G (fun a i=>bit (R a i))
    let l a := average ν (fun i=>bit (R a i))
    let q := 1-1/(2*y)
    let μ := energy G ν
    let s := (μ-T/y^2)/q
    R4Sphere.TF A → T≤beta A (mixedMass x y π ν) → ∀ a,q≤1-l a →
      s*(2*l a-1)≤s-2*μ-2*(1-q/(1-l a))*localResidual ν Q R a := by
  intro G A l q μ s tf bad a room
  let η := rightLaw (X:=X) ν
  let ξ := leftMass (Y:=Y) (fun k=>x*π k)
  have non i : 0≤ξ i := by
    cases i with
    | inl b => exact mul_nonneg xp (p.1 b)
    | inr j => exact le_rfl
  have mass : (∑ i,ξ i)=1-y := by simp only [ξ,leftMass,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    sum_const_zero,add_zero,←mul_sum,p.2,mul_one];linarith only [total]
  have pay := residual_removal A tf ξ η non (right_law_probability v) yp mass
    (by rwa [normalized_small_shore] : T≤beta A (fun i=>ξ i+y*η i)) (.inl a)
  dsimp only at pay
  have m : row A η (.inl a)=l a := row_at_mark P G R ν a
  have e : energy A η=μ := right_energy P G _ ν
  have j : energy A (fun i=>η i-neighborMass A η (.inl a) i)=localResidual ν Q R a :=
    mark_residual_energy P Q R ν a
  rw [m,e,j] at pay;exact pay room

theorem physical_skew_bounds (P : M X) (Q : Y→Y→Bool) (R : X→Y→Bool)
    (π : V X) (p : capacities π) (ν : V Y) (v : capacities ν)
    {x y T α m₀ : ℝ} (xp : 0≤x) (yp : 1/2<y) (total : x+y=1) (alpha : α≤1/2)
    (m0 : 0≤m₀) (low : ∀ a,0<π a → m₀≤localResidual ν Q R a) :
    let G i j := bit (Q i j)
    let A := blockGraph P G (fun a i=>bit (R a i))
    let l a := average ν (fun i=>bit (R a i))
    let q := 1-1/(2*y)
    let μ := energy G ν
    let s := (μ-T/y^2)/q
    let L := average π l
    let M := average π (fun a=>|average ν (fun i=>signedBit (R a i))|)
    let rest := max (1-α/y) (μ/s)
    let top := (s-2*μ-2*(1-q/rest)*m₀)/s
    R4Sphere.TF A → T≤beta A (mixedMass x y π ν) → 0<s → (∀ a,0<π a → y*l a≤α) →
    M≤1 ∧ M≤1-2*L+2*max 0 ((s-2*μ)/s) ∧ (q<rest → 2*L-1≤top ∧ M≤1-2*L+2*max 0 top) := by
  intro G A l q μ s L M rest top tf bad s0 ind
  have y0 : 0<y := by linarith
  have q0 : 0<q := by dsimp [q];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  have room a (ha : 0<π a) : q≤1-l a := by
    have little : l a≤(1/2)/y := (le_div_iff₀ y0).mpr ((mul_comm _ _).trans_le ((ind a ha).trans alpha))
    have same : (1/2:ℝ)/y=1/(2*y) := by ring
    dsimp [q];rw [same] at little;linarith
  exact same_root_skew π p ν v R (localResidual ν Q R) s0 q0 y0 m0 low ind room
    (fun a ha=>block_skew_purchase P Q R π p ν v xp yp total tf bad a (room a ha))
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.block_skew_purchase
#print axioms SparseHalfSuite.Cuts.physical_skew_bounds
