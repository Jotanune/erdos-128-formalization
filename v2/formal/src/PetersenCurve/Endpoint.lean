import PetersenCurve.Push
import PetersenCurve.Optimal

/- Equality and both converses for weighted finite simple graphs. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

open Examples

def uniform : Name → ℝ := fun _ => 1/10

theorem unit_raw (a : Name) : raw 1 1 2 a=1 := by cases a <;> norm_num [raw]

theorem uniform_cut : cutInternalEnergy petersen uniform (first 1)=3/100 := by
  have he : restricted uniform (first 1)ᶜ =
      fun i => (1:ℝ)/10 * restricted (raw 1 1 2) (first 1)ᶜ i := by
    funext i
    unfold restricted
    split_ifs <;> simp [uniform,unit_raw]
  rw [cutInternalEnergy,energy_restricted_independent _ _ _ first_indep,zero_add,he,energy_scale]
  rw [second_raw (b:=1) le_rfl (by decide) (L:=1) (by norm_num)]
  norm_num

theorem uniform_floor : NoCheapHalf petersen uniform (1/50) := by
  intro f hf
  have h (i : Name) : 0≤10*f i ∧ 10*f i ≤ raw 1 1 2 i := by
    have hh := hf.1 i
    rw [unit_raw]
    unfold uniform at hh
    constructor <;> linarith only [hh.1,hh.2]
  have low := lower_raw (n:=1) (b:=1) le_rfl (by decide) (L:=1) (by norm_num) (m:=2)
    (by norm_num) le_rfl h (by rw [←mul_sum,hf.2];norm_num)
  rw [energy_scale] at low
  unfold petersen
  linarith only [low]

theorem IsPetersen.bound (witness : IsPetersen G w) (hw : Normalized w) :
    cut G w≤3/100 ∧ 1/50≤beta G w := by
  obtain ⟨π,m,h⟩ := witness
  have he : push w π=uniform := funext m
  refine ⟨(push_cut h hw (first 1)).trans_eq (by rw [he,uniform_cut]),lower_beta hw ?_⟩
  intro f hf
  have hp := push_half π hf
  rw [he] at hp
  rw [push_energy h hf.1]
  exact uniform_floor _ hp

theorem finite_endpoint (tf : TriangleFree G) (hw : Normalized w) :
    (cut G w ≤ 3/100 ∧ 1/50 ≤ beta G w) ↔ IsPetersen G w := by
  refine ⟨?_,fun h => h.bound hw⟩
  rintro ⟨hc,hb⟩
  obtain ⟨X,Y,p⟩ := tight tf hw start_data.2.1.le (by norm_num) (by
    norm_num [budget];exact hc) (by norm_num [height];exact hb)
  exact p.isPetersen

theorem balanced_values (tf : TriangleFree G) (hw : Normalized w)
    (h : IsPetersen G w) : cut G w=3/100 ∧ beta G w=1/50 := by
  obtain ⟨hc,hb⟩ := h.bound hw
  obtain ⟨S,hS,hs⟩ := ordered G w
  have hr : cutInternalEnergy G w S≤budget (2/5) := by
    rw [hS]
    norm_num [budget]
    exact hc
  obtain ⟨-,-,j,q,t⟩ := rigidity tf hw start_data.2.1.le (by norm_num) hr hs
    (by norm_num [height];exact hb)
  rw [←hS,cutInternalEnergy,j,q,t]
  norm_num [budget,height]

end
end L128.PetersenCurve
#check L128.PetersenCurve.finite_endpoint
#print axioms L128.PetersenCurve.finite_endpoint
#print axioms L128.PetersenCurve.balanced_values

