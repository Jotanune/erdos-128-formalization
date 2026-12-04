import Main_ReferenceGram
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

def pairSum (ν : V Y) (F : Y→Y→ℝ) := ∑ e : Y×Y,ν e.1*ν e.2*F e.1 e.2

theorem pair_scale (ν g : V Y) (F : Y→Y→ℝ) :
    pairSum ν (fun i j=>g i*g j*F i j)=∑ i,(ν i*g i)*(∑ j,(ν j*g j)*F i j) := by
  unfold pairSum;rw [Fintype.sum_prod_type];simp_rw [mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

theorem weighted_trace (π : V X) (p0 : ∀ a,0≤π a) (S : X→Y→ℝ)
    (ν g : V Y) (w0 : ∀ i,0≤ν i) (g0 : ∀ i,0≤g i) (side : Y→Bool)
    (B : Y→Y→Bool) (onlyCross : ∀ i j,B i j=true → side i≠side j)
    (positive : ∀ i j,B i j=true → 0<g i*g j) :
    let K := gram π S
    let mask (i j : Y) := if B i j then K i j else 0
    let H := pairSum ν (fun i j=>if B i j then (g i*g j)⁻¹ else 0)
    2*(pairSum ν mask)^2≤H*pairSum ν (fun i j=>g i*g j*(K i j)^2) := by
  let K := gram π S
  let wt (e : Y×Y) := ν e.1*ν e.2
  let h (e : Y×Y) := wt e*(if B e.1 e.2 then (g e.1*g e.2)⁻¹ else 0)
  let t (e : Y×Y) := wt e*(if B e.1 e.2 then g e.1*g e.2*(K e.1 e.2)^2 else 0)
  let s (e : Y×Y) := wt e*(if B e.1 e.2 then K e.1 e.2 else 0)
  have wp (e : Y×Y) : 0≤wt e := mul_nonneg (w0 _) (w0 _)
  have hs e : 0≤h e := mul_nonneg (wp _) (ite_nonneg (inv_nonneg.mpr (mul_nonneg (g0 _) (g0 _))) le_rfl)
  have ts e : 0≤t e := mul_nonneg (wp _) (ite_nonneg (mul_nonneg (mul_nonneg (g0 _) (g0 _)) (sq_nonneg _)) le_rfl)
  have identity (e : Y×Y) : (s e)^2=h e*t e := by
    by_cases active : B e.1 e.2=true
    · have non := (positive _ _ active).ne'
      simp only [s,h,t,active,if_true];field_simp;ring
    · simp [s,h,t,active]
  have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun e _=>hs e) (fun e _=>ts e) (fun e _=>identity e)
  let edge i j := if side i≠side j then (K i j)^2 else 0
  have cmp e : t e≤wt e*(g e.1*g e.2*edge e.1 e.2) := by
    by_cases active : B e.1 e.2=true
    · simp [t,edge,active,onlyCross _ _ active]
    · simp [t,active]
      apply mul_nonneg (wp _);apply mul_nonneg (mul_nonneg (g0 _) (g0 _));dsimp [edge];split <;> positivity
  have add := sum_le_sum (s:=univ) (fun e _=>cmp e)
  change (∑ e,t e)≤pairSum ν (fun i j=>g i*g j*edge i j) at add
  rw [pair_scale] at add
  have half := opposite_block π p0 S (fun i=>ν i*g i) side
  change 2*(∑ i,ν i*g i*(∑ j,ν j*g j*edge i j))≤_ at half
  have both : 2*(∑ e,t e)≤pairSum ν (fun i j=>g i*g j*(K i j)^2) := by
    rw [pair_scale];linarith only [add,half]
  have gain := mul_le_mul_of_nonneg_left both (sum_nonneg (s:=univ) (fun e _=>hs e))
  change 2*(∑ e,s e)^2≤(∑ e,h e)*pairSum ν (fun i j=>g i*g j*(K i j)^2)
  linarith only [gain,cs]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.pair_scale
#print axioms SparseHalfSuite.Cuts.weighted_trace
