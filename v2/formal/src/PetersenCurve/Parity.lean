import PetersenCurve.Orientation

/- The first and second moments of the number of hits force odd
parity as soon as the zero word is absent. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {i z u : V}

omit [Fintype V] in
theorem hit_sq (G : SimpleGraph V) (z u : V) : hit G z u^2=hit G z u := by
  unfold hit
  split_ifs <;> norm_num

omit [Fintype V] in
theorem hit_eq (G : SimpleGraph V) (z u : V) : bit G u z=2*hit G z u-1 := by
  rw [hit_rev,hit_bit];ring

theorem pair_formula (G : SimpleGraph V) (X : V → ℝ) (u z : V) :
    dot G X u z=4*(∑ i,X i*(hit G u i*hit G z i))-2*weightedDegree G X u-
      2*weightedDegree G X z+∑ i,X i := by
  rw [←hit_mass,←hit_mass]
  simp only [dot,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [hit_eq G u i,hit_eq G z i];ring

def Frame.clean (M : Frame G X Y) : Prop := ∀ i,0<X i → 1≤M.dn i
def Frame.crop (M : Frame G X Y) (i : V) :=
  hit G M.a.a i * hit G M.b.a i + hit G M.a.a i * hit G M.c.a i +
    hit G M.b.a i * hit G M.c.a i

theorem Frame.crop_formula (M : Frame G X Y) (i : V) :
    (M.dn i-1)*(3-M.dn i)=3*M.dn i-3-2*M.crop i := by
  unfold Frame.dn Frame.crop
  linarith only [hit_sq G M.a.a i,hit_sq G M.b.a i,hit_sq G M.c.a i]

theorem Frame.ceiling (M : Frame G X Y) (i : V) : M.dn i≤3 := by
  unfold Frame.dn hit
  split_ifs <;> norm_num

namespace Tight
variable (p : Tight G w X Y (2/5))
include p

theorem x_class (u : V) (hu : 0<Y u) : ∑ i,X i*hit G u i=1/5 := by
  rw [hit_mass,(p.y_deg hu).1];norm_num

theorem x_pair (A B : Pole G Y) (h : dot G X A.a B.a=0) :
    ∑ i,X i*(hit G A.a i*hit G B.a i)=1/10 := by
  rw [pair_formula,(p.y_deg A.pos).1,(p.y_deg B.pos).1,p.d.first] at h
  linarith only [h]

theorem parity (M : Frame G X Y) (hc : M.clean) (hi : 0<X i) :
    M.dn i=1 ∨ M.dn i=3 := by
  have H (j : V) (hj : 0<X j) : 0≤(M.dn j-1)*(3-M.dn j) :=
    mul_nonneg (sub_nonneg.mpr (hc _ hj)) (sub_nonneg.mpr (M.ceiling _))
  have h : ∑ j,X j*((M.dn j-1)*(3-M.dn j))=0 := by
    have d : ∑ i,X i*M.dn i=3/5 := by
      simp only [Frame.dn,mul_add,sum_add_distrib,p.x_class _ M.a.pos,p.x_class _ M.b.pos,
        p.x_class _ M.c.pos]
      norm_num
    have e : ∑ i,X i*M.crop i=3/10 := by
      simp only [Frame.crop,mul_add,sum_add_distrib,p.x_pair M.a M.b M.ab,p.x_pair M.a M.c M.ac,
        p.x_pair M.b M.c M.bc]
      norm_num
    simp only [M.crop_formula,mul_sub,sum_sub_distrib,←sum_mul,mul_left_comm _ (3:ℝ),
      mul_left_comm _ (2:ℝ),←mul_sum,d,e,p.d.first]
    norm_num
  have hh := zero_on_supp p.d.left H h.le hi
  exact (mul_eq_zero.mp hh).imp sub_eq_zero.mp (fun he => (sub_eq_zero.mp he).symm)

end Tight
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.Tight.parity

