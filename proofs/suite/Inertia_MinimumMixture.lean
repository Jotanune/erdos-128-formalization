import Inertia_SmallSteps
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C]

theorem law_compact (C : Type) [Fintype C] : IsCompact {p : V C | capacities p} := by
  have eq : {p : V C | capacities p}=Set.Icc (0 : V C) (fun _=>1) ∩ {p : V C | ∑ c,p c=1} := by
    ext p
    change capacities p ↔ (0≤p ∧ p≤fun _=>1) ∧ ∑ c,p c=1
    constructor
    · intro h
      exact ⟨⟨h.1,fun c=> (single_le_sum (f:=p) (fun i _=>h.1 i) (mem_univ c)).trans_eq h.2⟩,h.2⟩
    · intro h;exact ⟨h.1.1,h.2⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq (continuous_finset_sum _ (fun i _=>continuous_apply i)) continuous_const)

def mixture (g : C→V I) (p : V C) (i : I) := ∑ c,p c*g c i

theorem finite_mixture_projection [Nonempty C] (g : C→V I) :
    ∃ p : V C,capacities p ∧ ∀ c,(∑ i,mixture g p i^2)≤∑ i,mixture g p i*g c i := by
  classical
  let atom (c : C) (d : C) : ℝ := if c=d then 1 else 0
  have atomLaw c : capacities (atom c):=⟨fun d=>by by_cases h : c=d <;> simp [atom,h],by simp [atom]⟩
  let E (p : V C) := ∑ i,mixture g p i^2
  have cont:Continuous E:=by unfold E mixture;fun_prop
  obtain ⟨p,hp,minimal⟩:=(law_compact C).exists_isMinOn ⟨_,atomLaw (Classical.arbitrary C)⟩ cont.continuousOn
  change capacities p at hp
  refine ⟨p,hp,?_⟩
  intro c
  let m:=mixture g p
  let d (i : I):=g c i-m i
  let a:=∑ i,m i*d i
  let b:=∑ i,d i^2
  have slope : -2*a≤0 := by
    apply small_slope_limit (c:=-b)
    intro ε ep
    let t:=min (ε/2) (1/2)
    have tp : 0<t:=lt_min (half_pos ep) (by norm_num)
    have under : t≤1:= (min_le_right _ _).trans (by norm_num : (1:ℝ)/2≤1)
    let q (j : C):=(1-t)*p j+t*atom c j
    have hq : capacities q:=by
      constructor
      · intro j;exact add_nonneg (mul_nonneg (sub_nonneg.mpr under) (hp.1 j)) (mul_nonneg tp.le ((atomLaw c).1 j))
      · simp only [q,sum_add_distrib,←mul_sum,hp.2,(atomLaw c).2];ring
    have field i : mixture g q i=m i+t*d i:=by
      have split (j : C) : q j*g j i=(1-t)*(p j*g j i)+t*(atom c j*g j i):=by unfold q;ring
      change (∑ j,q j*g j i)=_
      simp_rw [split,sum_add_distrib,←mul_sum]
      have point : (∑ j,atom c j*g j i)=g c i:=by simp [atom,ite_mul]
      rw [point];change (1-t)*m i+t*g c i=m i+t*(g c i-m i);ring
    have delta : E q=E p+2*t*a+t^2*b := by
      have expand i : mixture g q i^2=m i^2+(2*t)*(m i*d i)+t^2*(d i^2):=by rw [field];ring
      change (∑ i,mixture g q i^2)=_
      simp_rw [expand,sum_add_distrib,←mul_sum];rfl
    have cost : E p≤E q:=minimal hq
    refine ⟨t,tp,(min_le_left _ _).trans_lt (by linarith : ε/2<ε),?_⟩
    rw [delta] at cost;nlinarith only [cost]
  have grad : a=(∑ i,m i*g c i)-(∑ i,m i^2):=by
    simp [a,d,mul_sub,sum_sub_distrib,pow_two]
  dsimp only [m] at grad
  linarith only [slope,grad]

end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.law_compact
#print axioms SparseHalfSuite.Balance.finite_mixture_projection
