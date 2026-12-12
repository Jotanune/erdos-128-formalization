import Tariff.Profile

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
open Filter Topology
open Universal (Subweight)
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w Q P F : V → ℝ} {A : V → V → ℝ}

def α (r : Rate) (σ : ℝ) : ℝ := 1/2+σ*(r.L:ℝ)
def δ (r : Rate) (σ : ℝ) : ℝ := 1/2-σ*(r.L:ℝ)
def direct (r : Rate) (σ y : ℝ) : ℝ := (r.a:ℝ)*y^2-σ*(r.k:ℝ)*y-(r.c:ℝ)
def score (r : Rate) (σ X Y y : ℝ) := direct r σ y + α r σ*X + δ r σ*Y

def Claim (r : Rate) (σ : ℝ) : Prop :=
  ∀ X Y y, Profile X Y y → 0 ≤ score r σ X Y y

theorem transfer {r : Rate} (pos : Claim r 1) (neg : Claim r (-1)) :
    Valid.{u} r := by
  intro V inst G w A h hh hr p hp
  let W := fun i=>1/2*(w i+p i)
  let U := fun i=>1/2*(w i-p i)
  have hn : ∀ i, 0≤W i := by
    intro i
    unfold W
    linarith only [(hp i).1]
  have hl : ∀ i, 0≤U i := by
    intro i
    unfold U
    linarith only [(hp i).2]
  have ht : ∀ i,W i+U i=w i := fun i=>by unfold W U; ring
  have hw : mass w = 1 := h.hw.2
  rcases le_total 0 (mass p) with hy | hy
  · have hm : mass W=(1+mass p)/2 := by
      unfold W
      rw [mass_scale,mass_add,hw];ring
    have H:=pos _ _ _ (profile (show Shores G w A W U (mass p) from ⟨h,hh,hr,hn,hl,ht,hm,hy⟩))
    convert H using 1
    unfold score W U direct α δ
    rw [scaling h,scaling h,E_add h,E_sub h,J_sym h w p]
    unfold rho E;ring
  · have hm : mass U=(1+ -mass p)/2 := by
      unfold U
      rw [mass_scale,mass_sub,hw];ring
    have H:=neg _ _ _ (profile (show Shores G w A U W (-mass p) from
      ⟨h,hh,hr,hl,hn,fun i=>by rw [add_comm,ht],hm,neg_nonneg.mpr hy⟩))
    convert H using 1
    unfold score W U direct α δ
    rw [scaling h,scaling h,E_add h,E_sub h,J_sym h w p]
    unfold rho E;ring

end
end L128.Tariff
#check L128.Tariff.transfer
#print axioms L128.Tariff.transfer
