import Colours.Intensity

/-! A single threshold chosen before all selector tests. Ties are shared by one common fraction. -/
namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

def ltPart (U a : V → ℝ) (t : ℝ) : V → ℝ := fun i=>if a i<t then U i else 0
def lePart (U a : V → ℝ) (t : ℝ) : V → ℝ := fun i=>if a i≤t then U i else 0

def Box (U f : V → ℝ) : Prop := ∀ i, 0≤f i ∧ f i≤U i

theorem crossing {a : V → ℝ} {h L : ℝ} (hu : ∀ i,0≤U i)
    (ha : ∀ i,0≤a i) (hl : 0≤L) (hc : ∀ i,0<U i → a i ≤ L)
    (hh : 0≤h) (hs : h ≤ mass U) :
    ∃ T : ℝ, 0≤T ∧ T≤L ∧ mass (ltPart U a T) ≤ h ∧ h ≤ mass (lePart U a T) := by
  let S:=insert 0 (insert L (univ.image a))
  have top : lePart U a L=U := by
    funext i
    rcases (hu i).eq_or_lt with hz|hz
    · simp [lePart,←hz]
    · exact if_pos (hc i hz)
  let W := S.filter fun t=>0≤t ∧ h≤mass (lePart U a t)
  have he : L ∈ W := mem_filter.mpr ⟨by simp [S],hl,by rw [top];exact hs⟩
  let T:=W.min' ⟨L,he⟩
  have ht := mem_filter.mp (W.min'_mem ⟨L,he⟩)
  refine ⟨T,ht.2.1,W.min'_le _ he,?_,ht.2.2⟩
  rcases (show 0≤T from ht.2.1).eq_or_lt with e|e
  · have H : ltPart U a T=fun _=>0 := funext fun i=>if_neg (not_lt.mpr (e ▸ ha i))
    rw [H,mass,sum_const_zero]
    exact hh
  let I:=S.filter (fun t=> t<T)
  have hn : 0∈I := mem_filter.mpr ⟨by simp [S],e⟩
  let q:=I.max' ⟨0,hn⟩
  have hq : q∈I := I.max'_mem _
  have hp : 0≤q := I.le_max' _ hn
  have hqt := (mem_filter.mp hq).2
  have H : ltPart U a T=lePart U a q := by
    funext i
    have H₁ : a i<T ↔ a i≤q := by
      refine ⟨fun h=>I.le_max' _ (mem_filter.mpr ⟨?_,h⟩),fun h=>lt_of_le_of_lt h hqt⟩
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem a (mem_univ i)))
    simp only [ltPart,lePart,H₁]
  rw [H]
  by_contra! h'
  have hv : q∈W := mem_filter.mpr ⟨(mem_filter.mp hq).1,hp,h'.le⟩
  exact not_lt_of_ge (show T≤q from W.min'_le _ hv) hqt

theorem quantile {a : V → ℝ} {h L : ℝ} (hu : ∀ i,0≤U i)
    (ha : ∀ i,0≤a i) (hl : 0≤L) (hc : ∀ i,0<U i → a i ≤ L)
    (hh : 0≤h) (hs : h ≤ mass U) :
    ∃ T : ℝ, 0≤T ∧ T≤L ∧ ∃ f, Box U f ∧ mass f=h ∧
      ∀ g, Box U g → lawMean f (fun i=>a i-T)≤lawMean g (fun i=>a i-T) := by
  obtain ⟨T,hT,hTL,hl',hr⟩:=crossing hu ha hl hc hh hs
  let l:=ltPart U a T
  let r:=lePart U a T
  let m:=mass r-mass l
  let v:=h-mass l
  have hv : 0 ≤ v := sub_nonneg.mpr hl'
  have hm : v ≤ m := sub_le_sub hr le_rfl
  have hp : 0≤m := hv.trans hm
  let q:=v/m
  have hq : 0≤q := div_nonneg hv hp
  have huq : q≤1 ∧ q*m=v := by
    rcases hp.eq_or_lt with he|he
    · have h₀ : v=0 := by linarith
      simp [q,h₀]
    · exact ⟨(div_le_one he).mpr hm,div_mul_cancel₀ _ he.ne'⟩
  let f:=fun i=>l i+q*(r i-l i)
  have whole (i : V) (hi : a i<T) : f i=U i := by
    simp [f,l,r,ltPart,lePart,hi,hi.le]
  have zero (i : V) (hi : T<a i) : f i=0 := by
    simp [f,l,r,ltPart,lePart,hi.not_ge,hi.not_gt]
  refine ⟨T,hT,hTL,f,?_,?_,?_⟩
  · intro i
    rcases lt_trichotomy (a i) T with hi|hi|hi
    · rw [whole _ hi]; exact ⟨hu i,le_rfl⟩
    · simpa only [f,l,r,ltPart,lePart,hi,lt_self_iff_false,if_false,le_refl,
        if_true,sub_zero,zero_add] using
        And.intro (mul_nonneg hq (hu i)) (mul_le_of_le_one_left (hu i) huq.1)
    · rw [zero _ hi]; exact ⟨le_rfl,hu i⟩
  · unfold f
    rw [mass_add,mass_scale,mass_sub,show q*(mass r-mass l)=h-mass l from huq.2]
    ring
  · intro g hg
    refine sum_le_sum fun i _=>?_
    dsimp only
    rcases lt_trichotomy (a i) T with hi|hi|hi
    · rw [whole _ hi]
      exact mul_le_mul_of_nonpos_right (hg i).2 (sub_nonpos.mpr hi.le)
    · rw [hi,sub_self,mul_zero,mul_zero]
    · rw [zero _ hi,zero_mul]
      exact mul_nonneg (hg i).1 (sub_nonneg.mpr hi.le)

end
end L128.Colours
#print axioms L128.Colours.crossing
#print axioms L128.Colours.quantile
