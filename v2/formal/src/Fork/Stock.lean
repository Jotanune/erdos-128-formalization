import Curve.Main
import Selection.Corollaries

/- Quota and proportional filling from a reserve chosen inside the
heavier side. Both orientations of the original purchase are allowed.
The zero-defect case is independent of every division by the mass. -/
namespace L128.Bound23.Price.Fork
open Erdos128 Universal Universal.Price Curve.Reserve
noncomputable section
set_option maxHeartbeats 1500000
universe u

structure Chosen {V : Type u} [Fintype V] (w P : V → ℝ) (d : ℝ) : Prop where
  bought : Subweight w P
  mass : ∑ i,P i=(1+d)/2

structure Stock {V : Type u} [Fintype V] (w P H : V → ℝ) (d l r : ℝ) : Prop where
  side : l=1 ∨ l= -1
  sign : 0 ≤ l*d
  hn : ∀ i, 0 ≤ H i
  kept : l=1 → ∀ i, H i ≤ P i
  free : l= -1 → ∀ i, H i ≤ w i-P i
  mass : 2*(∑ i,H i)=r
  quota : l*d ≤ r

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w P H : V → ℝ}
variable {d l r : ℝ}

theorem Stock.accept (h : Stock w P H d l r) (hP : Chosen w P d)
    {F : V → ℝ} (hf : PhysicalPortion H (l*d/2) F) :
    PhysicalHalf w (fun i => P i+(-l)*F i) := by
  constructor
  · intro i
    rcases h.side with he | he
    · have h₁ := (hf.1 i).2.trans (h.kept he i)
      rw [he]
      constructor <;> linarith only [h₁,(hf.1 i).1,(hP.bought i).2]
    · have h₁ := (hf.1 i).2.trans (h.free he i)
      rw [he]
      constructor <;> linarith only [h₁,(hf.1 i).1,(hP.bought i).1]
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,hP.mass,hf.2]
    rcases h.side with he|he <;> rw [he] <;> ring

theorem Stock.zero (h : Stock w P H d l r) (hr : r ≤ 0) : r=0 ∧ d=0 := by
  have hr' := h.sign.trans h.quota
  refine ⟨le_antisymm hr hr',?_⟩
  have hd := le_antisymm (h.quota.trans hr) h.sign
  rcases h.side with he|he <;> rw [he] at hd <;> linarith

theorem Stock.proportion (h : Stock w P H d l r) (hP : Chosen w P d)
    (sc : Scope G w) :
    0 ≤ r^2*(density G P-46/1000)-2*r*d*interaction G P H+d^2*density G H := by
  rcases le_or_gt r 0 with hr|hr
  · obtain ⟨rfl,rfl⟩ := h.zero hr
    simp
  have hn := div_nonneg h.sign hr.le
  have hu := (div_le_one hr).mpr h.quota
  have he : PhysicalHalf w (fun i => P i+(-d/r)*H i) := by
    have ha := h.accept hP (F:=fun i => (l*d/r)*H i) ⟨fun i =>
      ⟨mul_nonneg hn (h.hn i),mul_le_of_le_one_left (h.hn i) hu⟩,by
        rw [← Finset.mul_sum,show (∑ i,H i)=r/2 by linarith only [h.mass]]
        field_simp⟩
    convert ha using 1
    funext i
    rcases h.side with e|e <;> rw [e] <;> ring
  have hc := sc.ce _ he
  rw [energy_affine] at hc
  unfold density
  have h₁ : r^2*(energy G P+ -d/r * interaction G P H + (-d/r)^2 * energy G H) =
      r^2*energy G P-r*d*interaction G P H+d^2*energy G H := by field_simp;ring
  linarith only [h₁,mul_le_mul_of_nonneg_left hc (sq_nonneg r)]

theorem Stock.cubic (h : Stock w P H d l r) (hP : Chosen w P d)
    (sc : Scope G w) (bcl : Selection.Partitions.{u}) :
    0 ≤ r*(density G P-46/1000)-2*d*interaction G P H+(4/27)*(l*d)^3 := by
  rcases le_or_gt r 0 with hr|hr
  · obtain ⟨rfl,rfl⟩ := h.zero hr
    simp
  have hh : ∑ i,H i=r/2 := by linarith only [h.mass]
  let c (i : V) := (-l)*weightedDegree G P i
  obtain ⟨F,hF,hc⟩ := Selection.linear_selection bcl sc.tf h.hn hh (by positivity)
    (show 0 ≤ l*d/2 by linarith only [h.sign]) (by linarith only [h.quota]) c
  have id (K : V → ℝ) : ∑ i,K i*c i= -l*interaction G P K := by
    rw [interaction_eq_degree_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by unfold c;ring
  have he := sc.ce _ (h.accept hP hF)
  have hl : (-l)^2=1 := by rcases h.side with rfl|rfl <;> norm_num
  rw [energy_affine,hl,one_mul] at he
  rw [id,id] at hc
  have hs : (l*d/2)/(r/2)*(-l*interaction G P H)= -d*interaction G P H/r := by
    rcases h.side with e|e <;> rw [e] <;> ring
  rw [hs] at hc
  have h₁ : r*(8*(l*d/2)^3/(27*(r/2)) + -d * interaction G P H/r) =
      (2/27)*(l*d)^3-d*interaction G P H := by field_simp;ring
  unfold density
  linarith only [h₁,mul_le_mul_of_nonneg_left hc hr.le,mul_le_mul_of_nonneg_right he hr.le]

theorem Stock.free_cost (h : Stock w P H d l r) (hP : Chosen w P d)
    (sc : Scope G w) (hz : density G H=0) :
    0 ≤ r*(density G P-46/1000)-2*d*interaction G P H := by
  rcases le_or_gt r 0 with hr|hr
  · obtain ⟨rfl,rfl⟩ := h.zero hr
    simp
  have hc := h.proportion hP sc
  rw [hz] at hc
  apply le_of_mul_le_mul_left _ hr
  linarith only [hc]

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Stock.cubic
#print axioms L128.Bound23.Price.Fork.Stock.proportion
#print axioms L128.Bound23.Price.Fork.Stock.free_cost
