import R4_Density
import Mathlib.Data.Real.Sqrt
open Finset Filter Topology R3Spectral
namespace R4Sphere
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def sphereOn (w : V ι) : Set (V ι) := {x | (∑ i,(x i)^2)=1 ∧ ∀ i,w i=0 → x i=0}
theorem sphereCompact (w : V ι) : IsCompact (sphereOn w) := by
  let a : V ι := fun _=> -1
  let b : V ι := fun _=> 1
  apply (isCompact_Icc (a:=a) (b:=b)).of_isClosed_subset
  · have eq : sphereOn w={x : V ι | (∑ i,(x i)^2)=1} ∩ (⋂ i,⋂ (_ : w i=0),{x : V ι | x i=0}) := by
      ext x;simp [sphereOn]
    rw [eq]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun i=>isClosed_iInter fun _=>isClosed_eq (continuous_apply i) continuous_const)
  · intro x hx
    have le (i) : (x i)^2≤1:=by rw [←hx.1];exact Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i)
    exact ⟨fun i=>by change -1≤x i;nlinarith [le i],fun i=>by change x i≤1;nlinarith [le i]⟩

theorem normalized {p : V ι} {A : M ι} {c : ℝ} (g : Good A c p) :
    ∃ x ∈ sphereOn p,en A p x≤(c*∑ i,p i)*mass p x := by
  obtain ⟨x,hx,hp,cheap⟩:=g
  have pos : 0<∑ i,(x i)^2:=by
    by_contra! h
    have hh : ∑ i,(x i)^2=0:=le_antisymm h (Finset.sum_nonneg fun i _=>sq_nonneg _)
    have z (i) : x i=0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>sq_nonneg (x j))).mp hh i (Finset.mem_univ _)
      simpa using this
    simp [mass,z] at hp
  let k := (Real.sqrt (∑ i,(x i)^2))⁻¹
  have norm : k^2*(∑ i,(x i)^2)=1:=by
    dsimp [k];rw [inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  have scaleE := en_scale A p x 1 k
  have scaleM := mass_scale p x 1 k
  simp only [one_mul,one_pow,mul_one] at scaleE scaleM
  refine ⟨fun i=>k*x i,⟨?_,fun i hi=>by simp [hx i hi]⟩,?_⟩
  · simpa only [mul_pow,←Finset.mul_sum] using norm
  · rw [scaleE,scaleM]
    linarith only [mul_le_mul_of_nonneg_left cheap (sq_nonneg k)]

theorem closedPay (A : M ι) (c : ℝ) (w : V ι) :
    IsClosed {p : V ι | ∃ x ∈ sphereOn w,en A p x ≤ (c*∑ i,p i)*mass p x} := by
  let K := sphereOn w
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (sphereCompact w)
  let D : Set (V ι × K) := {v | en A v.1 v.2.val ≤ (c*∑ i,v.1 i)*mass v.1 v.2.val}
  have closed : IsClosed D := by
    have h : IsClosed {v : V ι × V ι | en A v.1 v.2≤(c*∑ i,v.1 i)*mass v.1 v.2} := by
      unfold en mass form row;apply isClosed_le <;> fun_prop
    exact h.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ closed using 1
  ext p
  constructor
  · rintro ⟨x,h,e⟩;exact ⟨(p,⟨x,h⟩),e,rfl⟩
  · rintro ⟨⟨p,x⟩,e,rfl⟩;exact ⟨x.val,x.property,e⟩

theorem weightedGood (A : M ι) (tf : TF A) (c : ℝ) (ub : UnweightedSignlessBound c)
    (w : V ι) (hw : w∈stdSimplex ℝ ι) : Good A c w := by
  classical
  let k : ι → Bool:=fun i=>decide (0<w i)
  have miss (i) (off:k i=false) : w i=0:=by
    have h : ¬0<w i:=by simpa [k] using off
    exact le_antisymm (le_of_not_gt h) (hw.1 i)
  have hp : ∃ i,0<w i:=by
    by_contra! h
    have z : ∀ i,w i=0:=fun i=>le_antisymm (h i) (hw.1 i)
    have := hw.2;simp [z] at this
  have near (n : ℕ) : ∃ x ∈ sphereOn w,
      en A (approxW w k n) x≤(c*∑ i,approxW w k n i)*mass (approxW w k n) x := by
    have someP : ∃ i,0<counts w k n i := by
      obtain ⟨i,hi⟩:=hp;exact ⟨i,by simp [counts,k,hi]⟩
    have g:=integerGood A tf c ub (counts w k n) someP
    have a:=scaleGood A c (((n:ℝ)+1)⁻¹) (by positivity) _ g
    have eq : (fun i=>((n:ℝ)+1)⁻¹*(counts w k n i:ℝ))=approxW w k n:=by funext i;simp [approxW,div_eq_mul_inv,mul_comm]
    rw [eq] at a
    obtain ⟨x,⟨unit,sup⟩,le⟩:=normalized a
    exact ⟨x,⟨unit,fun i hi=>sup i (by simp [approxW,counts,k,hi])⟩,le⟩
  have limit:= (closedPay A c w).mem_of_tendsto (tendsWeights w k hw.1 miss) (Filter.Eventually.of_forall near)
  obtain ⟨x,⟨unit,sup⟩,cheap⟩:=limit
  refine ⟨x,sup,?_,cheap⟩
  by_contra! h
  have zero:=le_antisymm h (Finset.sum_nonneg fun i _=>mul_nonneg (hw.1 i) (sq_nonneg (x i)))
  have every (i) : x i=0:=by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (hw.1 j) (sq_nonneg (x j)))).mp zero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with a|b
    · exact sup i a
    · simpa using b
  simp [every] at unit
#print axioms weightedGood
end
end R4Sphere
