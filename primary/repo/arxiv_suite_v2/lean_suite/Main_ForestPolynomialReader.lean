import Main_ForestDualPolynomial
import Main_ForestArithmeticJetBernstein
namespace SparseHalfSuite.Cuts
noncomputable section

def priceLower (high : Bool) (d h : ℝ) :=
  if high then max (1/2) (d/h) else d/h
def priceUpper (high : Bool) (d h α : ℝ) :=
  if high then min 1 ((α-d)/h) else min (1/2) (min 1 ((α-d)/h))

def ForestRow.degreeCover (z : ForestRow) (o : ForestObservable)
    (r L q k p s h t C α U : ℝ) : Prop :=
  ∀ d,0≤d → d≤α/2 → ∀ high : Bool, priceLower high d h≤priceUpper high d h α →
  let sign : ℝ := if high then 1 else -1
  let c := z.fixedPart r L s q k p t C d+o.constant r L sign d-(if high then z.K*d else 0)
  let a := o.coefficient z h r sign d
  (0≤a ∧ (c+a*priceUpper high d h α≤U ∨
      (0<d ∧ (d*h)*c+a*(d*(h-t)+C*max 0 (q-d)-k*(max 0 (q-d))^2)≤(d*h)*U))) ∨
  (a≤0 ∧ c+a*priceLower high d h≤U)

theorem polynomial_row_sound (z : ForestRow) (o : ForestObservable)
    (r L q k p s h t C α U : ℝ) (hp : 0<h)
    (weights : 0≤z.B ∧ 0≤z.K ∧ 0≤z.N) (checked : z.degreeCover o r L q k p s h t C α U) :
    z.majorant (o.value r L) r L q k p s h t C α U := by
  classical
  refine ⟨weights.1,weights.2.1,weights.2.2,?_⟩
  intro d W cell
  let high := decide ((1:ℝ)/2<W)
  let sign : ℝ := if high then 1 else -1
  let c := z.fixedPart r L s q k p t C d+o.constant r L sign d-(if high then z.K*d else 0)
  let a := o.coefficient z h r sign d
  obtain ⟨dmin,wmax,price⟩:=scalar_price_interval hp cell
  have inside : priceLower high d h≤W ∧ W≤priceUpper high d h α := by
    by_cases large : 1/2<W
    · have hh : high=true := decide_eq_true large
      rw [hh];exact ⟨max_le large.le dmin,wmax⟩
    · have hh : high=false := decide_eq_false large
      rw [hh];exact ⟨dmin,le_min (le_of_not_gt large) wmax⟩
  have row := checked d cell.1 cell.2.1 high (inside.1.trans inside.2)
  have bill : c+a*W≤U := by
    rcases row with ⟨apos,plain|⟨dp,poly⟩⟩|⟨aneg,low⟩
    · exact (add_le_add_left (mul_le_mul_of_nonneg_left inside.2 apos) _).trans plain
    · have hpos := mul_pos dp hp
      have pay := (le_div_iff₀ hpos).mp (price dp)
      apply le_of_mul_le_mul_left (a:=d*h) _ hpos
      change d*h*c+a*(d*(h-t)+C*max 0 (q-d)-k*(max 0 (q-d))^2)≤d*h*U at poly
      linarith only [poly,mul_le_mul_of_nonneg_left pay apos,show d*h*(c+a*W)=d*h*c+a*(W*(d*h)) by ring]
    · exact (add_le_add_left (mul_le_mul_of_nonpos_left inside.1 aneg) _).trans low
  have id := affine_forest_row z o r L s q k p h t C d W
  dsimp only at id ⊢
  rw [id];simpa only [c,a,sign,high,decide_eq_true_eq] using bill
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.polynomial_row_sound
