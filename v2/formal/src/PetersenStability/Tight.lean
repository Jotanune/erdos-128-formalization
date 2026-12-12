import PetersenStability.Payout

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


namespace Plan

variable (p : Plan G w)


theorem balanced_cut {s : Fin 5} (hd : p.totalDiff=0) (hl : p.leftOut=0) :
    cut G w≤3/100 := by
  let S:= {v|∃a,v∈p.field a∧spoke s a=true}
  have F : p.Follows S s := by
    intro a v hv _
    cases h:spoke s a
    · have hS : v∉S := by
        rintro ⟨b,hb,hb'⟩
        rw [p.disjoint hb hv,h] at hb'
        contradiction
      simp only [sided,hS,decide_false]
    have hS : v∈S := ⟨a,hv,h⟩
    simp only [sided,hS,decide_true]
  have K : ∀a v,v∈p.field a → 0<w v → sided Sᶜ v=away s a :=
    fun a v hv hw=>by rw [side_comp,F a v hv hw,away]
  have E (a : Name) : p.delta a=0 := by
    have H : |p.delta a|≤p.totalDiff:=single_le_sum (s:=univ) (f:=fun a=>|p.delta a|)
      (fun a _=>abs_nonneg _) (mem_univ a)
    exact abs_nonpos_iff.mp (H.trans_eq hd)
  have Z (v : V) : p.residual v=0 := by
    have H : p.residual v≤p.leftOut:=single_le_sum (s:=univ) (f:=p.residual)
      (fun u _=>p.bad_nn u) (mem_univ v)
    exact le_antisymm (H.trans_eq hl) (p.bad_nn v)
  have M (g : Colour) : 0≤p.missing g :=
    div_nonneg (sum_nonneg fun a _=>sum_nonneg fun b _=>
      mul_nonneg (both_box _ _ _).1 (vacancy_nn G (p.team_nn a) (p.team_nn b))) (by norm_num)
  have H (g : Colour) : energy G (p.stripe g)≤(countE g:ℝ)/200 := by
    have d : linear g p.delta=0 := by simp [linear,av,E]
    have L:=p.stripe_above g
    rw [d,hd] at L
    linarith only [L,M g]
  have A:=H (spoke s)
  have B:=H (away s)
  rw [(field_shape.1 s).1] at A
  rw [(field_shape.1 s).2] at B
  push_cast at A B
  apply (cut_le G w S).trans
  rw [cutInternalEnergy,p.split_restricted _ S F,p.split_restricted _ Sᶜ K]
  simp only [restricted,Z,ite_self,zero_add]
  linarith only [A,B]

include p in
theorem tight_law (h : 1/50≤ beta G w) : IsPetersen G w := by
  have P:=p.unpenalized
  unfold totalErr at P
  have D : p.totalDiff=0:= by linarith only [P,h,p.err_nn,p.left_nn,p.hole_nn]
  have E : p.leftOut=0:= by linarith only [P,h,p.err_nn,p.left_nn,p.hole_nn]
  exact (finite_endpoint p.tf p.hw).mp ⟨p.balanced_cut (s:=0) D E,h⟩

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.balanced_cut
#print axioms L128.PetersenStability.Plan.tight_law

