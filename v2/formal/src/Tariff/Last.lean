import Tariff.Initial
import Tariff.Potential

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
variable {d k : ℝ}
open Potential

structure Step (G : SimpleGraph V) (w : V → ℝ) (A : V → V → ℝ) (Q : V → ℝ)
    (k d : ℝ) : Prop where
  sc : Scene G w A
  half : High A w (1/50)
  sub : Subweight w Q
  lo : cutoff < k
  hi : k ≤ 1/2
  mc : mass Q = massAt k
  energy : E A Q=cub k
  degree : d*massAt k=topD k
  min : ∀ F, Subweight Q F → 1/2+cutoff≤mass F → mass F < mass Q →
    cub (mass F-1/2) < E A F
namespace Step
variable (h : Step G w A Q k d)
include h

theorem qp : ∀ i, 0≤Q i := fun i=>(h.sub i).1
theorem kp : 0<k := lt_trans (by unfold cutoff;norm_num) h.lo
theorem mp : 0<massAt k := by unfold massAt;linarith only [h.kp]
theorem deg (i : V) : 0≤D A Q i := D_nonneg h.sc h.qp i

theorem long_case (i : V) (hi : k≤D A Q i) :
    N A Q (D A Q) i ≤ (a+v*k+c*k^2)*D A Q i := by
  let s:=D A Q i
  have hp:=h.kp.trans_le hi
  have hs : Subweight (row A Q i) (fun j=>k/s*row A Q i j) :=
    shrink (fun j=>⟨(row_sub h.sc h.qp i j).1,le_rfl⟩) (div_nonneg h.kp.le hp.le)
      ((div_le_one hp).mpr hi)
  have he := h.half _ (show PhysicalHalf w (fun j=>Q j-k/s*row A Q i j) from
    ⟨inside h.sub (residual (inside (row_sub h.sc h.qp i) hs)),by
      change mass (fun j=>Q j-k/s*row A Q i j)=1/2
      rw [mass_sub,mass_scale,row_mass,show k/s*D A Q i=k from div_mul_cancel₀ _ hp.ne',h.mc]
      unfold massAt;ring⟩)
  rw [law_loss h.sc hs,mean_scale,h.energy] at he
  have hu : k/s * N A Q (D A Q) i ≤ cub k-1/50 := by
    unfold N;linarith only [he]
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hu
  unfold cub at hu
  apply le_of_mul_le_mul_left _ h.kp
  unfold s at *
  linarith only [hu]

theorem near_case (i : V) (hs : D A Q i≤k) (hi : k-D A Q i ≤cutoff) :
    N A Q (D A Q) i ≤
      cub k - 1/50*(1/2+(k-D A Q i))/(1/2-(k-D A Q i)) := by
  have hr:=residual (row_sub h.sc h.qp i)
  have hm : mass (fun j=>Q j-row A Q i j)=1/2+(k-D A Q i) :=
    by rw [mass_sub,row_mass,h.mc,massAt];ring
  have he := initial h.sc h.half (inside h.sub hr) (by linarith only [hm,hs]) (by linarith only [hm,hi])
  rw [hm,law_loss h.sc (i:=i) (fun j=>⟨(row_sub h.sc h.qp i j).1,le_rfl⟩),h.energy,
    show 1-(1/2+(k-D A Q i))=1/2-(k-D A Q i) by ring] at he
  unfold N
  linarith only [he]

theorem far_case (i : V) (hi : cutoff≤k-D A Q i) :
    N A Q (D A Q) i ≤ cub k - cub (k-D A Q i) := by
  have hr:=residual (row_sub h.sc h.qp i)
  have hm : mass (fun j=>Q j-row A Q i j)=1/2+(k-D A Q i) :=
    by rw [mass_sub,row_mass,h.mc,massAt];ring
  have hb : cub (k-D A Q i) ≤ E A (fun j=>Q j-row A Q i j) := by
    rcases (h.deg i).eq_or_lt with hz|hz
    · have hzero : row A Q i=0 := by
        exact funext fun j=>(sum_eq_zero_iff_of_nonneg (s:=univ) (f:=row A Q i)
          (fun p _=>(row_sub h.sc h.qp i p).1)).mp hz.symm _ (mem_univ j)
      simp [hzero,←hz,h.energy]
    have he := h.min _ hr (by linarith only [hm,hi]) (by rw [mass_sub,row_mass];linarith only [hz])
    rw [hm,show 1/2+(k-D A Q i)-1/2=k-D A Q i by ring] at he
    exact he.le
  rw [law_loss h.sc (i:=i) (fun j=>⟨(row_sub h.sc h.qp i j).1,le_rfl⟩),h.energy] at hb
  unfold N;linarith only [hb]

theorem contradict (L : ℝ)
    (hcase : ∀ i,N A Q (D A Q) i < (D A Q i)^2 + L*(D A Q i - d)) : False := by
  have hpos : 0<mass Q := h.mc.symm ▸ h.mp
  have ex : ∃ i, 0<Q i := by
    by_contra! hab
    exact hpos.not_ge (sum_nonpos fun i _=>hab i)
  obtain ⟨j,hj⟩:=ex
  have edge : lawMean Q (D A Q)=d*mass Q := by
    rw [h.mc,h.degree,topD,←h.energy,E,J]
    ring
  have hh : lawMean Q (N A Q (D A Q)) <
      lawMean Q (fun i=>(D A Q i)^2 + L*(D A Q i-d)) := by
    exact sum_lt_sum (fun i _=>mul_le_mul_of_nonneg_left (hcase i).le (h.qp i))
      ⟨_,mem_univ j,mul_lt_mul_of_pos_left (hcase j) hj⟩
  rw [lawD h.sc,lawMean_add,lawMean_smul,lawMean_sub,mean_const,edge,mul_comm d,sub_self,
    mul_zero,add_zero] at hh
  exact lt_irrefl _ hh
end Step

end
end L128.Tariff
#check L128.Tariff.Step.long_case
#print axioms L128.Tariff.Step.long_case
#check L128.Tariff.Step.near_case
#print axioms L128.Tariff.Step.near_case
#check L128.Tariff.Step.far_case
#print axioms L128.Tariff.Step.far_case
#check L128.Tariff.Step.contradict
#print axioms L128.Tariff.Step.contradict
