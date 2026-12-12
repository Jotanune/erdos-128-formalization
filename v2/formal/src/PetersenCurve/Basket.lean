import PetersenCurve.Frame

/- Select one class from each of the three complementary pairs. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {i z u : V}

omit [Fintype V] in
theorem hit_nn (G : SimpleGraph V) (z u : V) : 0≤hit G z u := by
  unfold hit
  split_ifs <;> norm_num

omit [Fintype V] in
theorem hit_rev (G : SimpleGraph V) (z u : V) : hit G z u=hit G u z := by
  rw [hit_bit,bit_rev,←hit_bit]

def Frame.up (M : Frame G X Y) (z : V) :=
  hit G M.a.b z + hit G M.b.b z + hit G M.c.b z
def Frame.dn (M : Frame G X Y) (z : V) :=
  hit G M.a.a z + hit G M.b.a z + hit G M.c.a z
def Frame.shop (M : Frame G X Y) (z : V) := Y z*M.up z

theorem Frame.up_nn (M : Frame G X Y) (z : V) : 0≤M.up z :=
  add_nonneg (add_nonneg (hit_nn _ _ _) (hit_nn _ _ _)) (hit_nn _ _ _)
theorem Frame.dn_nn (M : Frame G X Y) (z : V) : 0≤M.dn z :=
  add_nonneg (add_nonneg (hit_nn _ _ _) (hit_nn _ _ _)) (hit_nn _ _ _)

namespace Tight
variable (p : Tight G w X Y (2/5))
include p

theorem y_class (u : V) (hu : 0<Y u) : ∑ z,Y z*hit G u z=1/10 := by
  rw [hit_mass,(p.y_deg hu).2];norm_num

theorem shop_mass (M : Frame G X Y) : ∑ z,M.shop z=3/10 := by
  simp only [Frame.shop,Frame.up,mul_add,sum_add_distrib,p.y_class _ M.a.neg,p.y_class _ M.b.neg,
    p.y_class _ M.c.neg]
  norm_num

theorem opposite_mass (M : Frame G X Y) : ∑ z,Y z*M.dn z=3/10 := by
  simp only [Frame.dn,mul_add,sum_add_distrib,p.y_class _ M.a.pos,p.y_class _ M.b.pos,
    p.y_class _ M.c.pos]
  norm_num

theorem all_sites (M : Frame G X Y) (hz : 0<Y z) : M.up z+M.dn z=1 := by
  have H (u : V) (hu : 0<Y u) : 0≤M.up u+M.dn u-1 := by
    have e : M.up u+M.dn u=M.a.mass u+M.b.mass u+M.c.mass u := by
      unfold Frame.up Frame.dn Pole.mass pair;ring
    rw [e]
    rcases p.covering M hu with h|h|h
    · linarith only [p.occupied M.a h,M.b.nonneg u,M.c.nonneg u]
    · linarith only [p.occupied M.b h,M.a.nonneg u,M.c.nonneg u]
    · linarith only [p.occupied M.c h,M.a.nonneg u,M.b.nonneg u]
  apply sub_eq_zero.mp
  apply zero_on_supp p.d.right H _ hz
  simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,p.opposite_mass,
    p.d.second,show ∑ z,Y z*M.up z=3/10 from p.shop_mass M]
  norm_num

theorem shop_bounds (M : Frame G X Y) (z : V) : 0≤M.shop z ∧ M.shop z≤Y z := by
  refine ⟨mul_nonneg (p.d.right z) (M.up_nn _),?_⟩
  rcases (p.d.right z).eq_or_lt with h|h
  · rw [Frame.shop,←h,zero_mul]
  exact mul_le_of_le_one_right h.le (by linarith only [p.all_sites M h,M.dn_nn z])

theorem mirrored (A : Pole G Y) (hu : 0<Y u) (hz : 0<Y z) (e : G.Adj u z) :
    hit G A.b u=hit G A.a z := by
  have iff : G.Adj A.b u ↔ G.Adj A.a z := by
    rw [p.positive_side A hu,p.linked A.pos hz]
    unfold EquivCol OppCol
    exact forall_congr' (fun i => forall_congr' (fun hi => by rw [p.opposite hi hu hz e]))
  simp only [hit,iff]

theorem shop_zero (M : Frame G X Y) : energy G M.shop=0 := by
  unfold energy
  suffices hh : ∀ u z, (if G.Adj u z then M.shop u*M.shop z else 0)=0 by simp [hh]
  intro u z
  by_cases e : G.Adj u z
  · rw [if_pos e,Frame.shop,Frame.shop]
    rcases (p.d.right u).eq_or_lt with hu|hu
    · rw [←hu];ring
    rcases (p.d.right z).eq_or_lt with hz|hz
    · rw [←hz];ring
    have h : M.up u=M.dn z := by
      simp only [Frame.up,Frame.dn,p.mirrored _ hu hz e]
    by_cases h₀ : M.up u=0
    · rw [h₀];ring
    have h₁ : 1≤M.up u := by
      unfold Frame.up hit at h₀ ⊢
      split_ifs at * <;> norm_num at *
    have h₂ : M.up z=0 := by linarith only [p.all_sites M hz,h,h₁,M.up_nn z]
    rw [h₂];ring
  exact if_neg e

theorem class_degree (A : Pole G Y) (hi : 0<X i) :
    ∑ z,Y z*(hit G A.b z*hit G i z)=hit G A.a i/10 := by
  rw [show hit G A.a i/10=(∑ z,Y z*hit G A.b z)*hit G i A.a from
    by rw [p.y_class _ A.neg,hit_rev G i A.a];ring,sum_mul]
  simp only [mul_assoc]
  apply on_supp p.d.right
  intro z hz
  by_cases e : G.Adj A.b z
  · rw [hit_bit G i z,hit_bit G i A.a,(p.positive_side A hz).mp e i hi]
  simp [hit,e]

theorem shop_price (M : Frame G X Y) (hi : 0<X i) : weightedDegree G M.shop i=M.dn i/10 := by
  rw [←hit_mass]
  simp only [Frame.shop,Frame.up,Frame.dn,mul_assoc,add_mul,mul_add,sum_add_distrib,p.class_degree _ hi]
  ring

end Tight
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.Tight.shop_zero
#print axioms L128.PetersenCurve.Tight.shop_price

