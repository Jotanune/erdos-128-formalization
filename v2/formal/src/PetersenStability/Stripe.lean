import PetersenStability.Pointwise

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem left_scale (G : SimpleGraph V) (f g : V → ℝ) (c : ℝ) :
    interaction G (fun v=>c*f v) g = c*interaction G f g := by
  rw [interaction_symm,interaction_scale,interaction_symm]

theorem edge_eq {f h : Name → Name → ℝ} (p : ∀a b,P.Adj a b→f a b=h a b) :
    edgeSum f=edgeSum h :=
  le_antisymm (edge_le fun a b ha=>(p a b ha).le) (edge_le fun a b ha=>(p a b ha).ge)

theorem load_cover (g : Colour) (U : Family V) :
    load (fun v=>∑a,unit (g a)*U a v) = ∑a,unit (g a)*load (U a) := by
  unfold load
  rw [sum_comm]
  simp only [mul_sum]

theorem size_real (g : Colour) : ∑a,unit (g a)=(sizeOfMask g:ℝ) := by
  simp [sizeOfMask,unit]

theorem inc_real (g : Colour) (a : Name) : ∑b∈N a,unit (g b)=(inc g a:ℝ) := by
  simp [inc,unit]

theorem count_real (g : Colour) : edgeSum (bothIn g)=(countE g:ℝ) := by
  unfold edgeSum bothIn countE
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [←mul_sum,inc_real]
  cases h:g i <;> simp [h,unit]

namespace Plan

variable (p : Plan G w)


def stripe (g : Colour) (v : V) := ∑a,unit (g a)*p.team a v

theorem stripe_nn (g : Colour) (v : V) : 0≤p.stripe g v :=
  sum_nonneg fun a _=>mul_nonneg (unit_box _).1 (p.team_nn a v)

theorem stripe_sub (g : Colour) (v : V) : p.stripe g v≤cover p.team v :=
  sum_le_sum fun a _=>mul_le_of_le_one_left (p.team_nn a v) (unit_box _).2

theorem stripe_weight (g : Colour) :
    load (p.stripe g)=(sizeOfMask g:ℝ)/10 + part g p.delta := by
  unfold stripe part delta
  rw [load_cover,←size_real]
  simp only [mul_sub,sum_sub_distrib,←sum_mul]
  ring

theorem stripe_contact (g : Colour) (U : V → ℝ) :
    interaction G U (p.stripe g)=av U (fun v=>part g (p.contact v)) := by
  unfold stripe part contact
  rw [← sum_interact_right G U (fun a v=>unit (g a)*p.team a v),
    av_sum U _ (fun a v=>unit (g a)*weightedDegree G (p.team a) v)]
  simp only [interaction_scale,av_mul,Near.mean]

theorem stripe_count (g : Colour) :
    edgeSum (fun a b=>bothIn g a b*interaction G (p.team a) (p.team b)) =
      2*energy G (p.stripe g) := by
  rw [← interaction_self]
  let U : Family V:=fun a v=>unit (g a)*p.team a v
  change _=interaction G (cover U) (cover U)
  rw [←sum_interact_both,edge_sum]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
  unfold U
  rw [interaction_scale,left_scale]
  split_ifs with h
  · unfold bothIn;ring
  rw [p.no_adjacency h]
  ring

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.count_real
#print axioms L128.PetersenStability.Plan.stripe_weight
#print axioms L128.PetersenStability.Plan.stripe_contact
#print axioms L128.PetersenStability.Plan.stripe_count

