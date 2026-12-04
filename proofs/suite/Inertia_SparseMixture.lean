import Inertia_MixtureRelation
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C]

theorem reduce_active (a : C→V I) (i₀ : I) (unit : ∀ c,a c i₀=1)
    {p : V C} (hp : capacities p) (large : Fintype.card I < (activeChoices p).card) :
    ∃ q : V C,capacities q ∧ mixture a q=mixture a p ∧ (activeChoices q).card<(activeChoices p).card := by
  classical
  obtain ⟨z,out,ann,hit⟩:=active_relation a p large
  let positive:=univ.filter (fun c=>0<z c)
  obtain ⟨u,hu⟩:=hit
  obtain ⟨r,hr,best⟩:=positive.exists_min_image (fun c=>p c/z c) ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have zr : 0<z r:=(mem_filter.mp hr).2
  have toActive c (h : 0<z c): c∈activeChoices p:=by
    by_contra absent;rw [out c absent] at h;exact lt_irrefl _ h
  have pr : 0<p r:=(mem_filter.mp (toActive r zr)).2
  let t:=p r/z r
  have step : 0<t:=div_pos pr zr
  let q (c : C):=p c-t*z c
  have non c : 0≤q c:=by
    apply sub_nonneg.mpr
    by_cases h : 0<z c
    · exact (le_div_iff₀ h).mp (best c (mem_filter.mpr ⟨mem_univ _,h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos step.le (le_of_not_gt h)).trans (hp.1 c)
  have tangent : (∑ c,z c)=0:=by simpa only [unit,mul_one] using ann i₀
  refine ⟨q,⟨non,by simp [q,sum_sub_distrib,←mul_sum,tangent,hp.2]⟩,?_,?_⟩
  · funext i;unfold mixture;simp only [q,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,ann,mul_zero,sub_zero]
  · have contained : activeChoices q ⊆ activeChoices p:=by
      intro c hc;by_contra outside
      have pos:0<q c:=(mem_filter.mp hc).2
      have pc : ¬0<p c:=fun yes=>outside (mem_filter.mpr ⟨mem_univ _,yes⟩)
      simp [q,out c outside] at pos;exact pc pos
    have qr : q r=0:=by dsimp only [q,t];field_simp
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨contained,?_⟩
    intro eq
    have mem : r∈activeChoices q:=eq ▸ toActive r zr
    have strict := (mem_filter.mp mem).2
    rw [qr] at strict;exact lt_irrefl _ strict

theorem sparse_preserving (a : C→V I) (i₀ : I) (unit : ∀ c,a c i₀=1)
    {p : V C} (hp : capacities p) :
    ∃ q : V C,capacities q ∧ mixture a q=mixture a p ∧ (activeChoices q).card≤Fintype.card I := by
  classical
  let P (n : ℕ):=∃ q : V C,capacities q ∧ mixture a q=mixture a p ∧ (activeChoices q).card=n
  have hx : ∃ n,P n:=⟨_,p,hp,rfl,rfl⟩
  obtain ⟨q,hq,same,sz⟩:=Nat.find_spec hx
  refine ⟨q,hq,same,le_of_not_gt ?_⟩
  intro large
  obtain ⟨q',law,fields,lt⟩:=reduce_active a i₀ unit hq large
  have shorter : P ((activeChoices q').card):=⟨q',law,fields.trans same,rfl⟩
  exact (Nat.find_min hx (lt.trans_eq sz)) shorter

end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.reduce_active
#print axioms SparseHalfSuite.Balance.sparse_preserving
