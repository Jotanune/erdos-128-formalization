import Paths.Dispersion

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


structure Extremal (t : ℝ) : Prop where
  band : Band K.r t
  exact_u : SharpCycle K t

theorem support_vanish {f : ι → ℝ} (hf : ∀ i,0<K.w i → 0 ≤ f i) (h : K.av f ≤ 0) {i : ι}
    (hi : 0 < K.w i) : f i=0 := by
  have hh : K.w i*f i ≤ K.av f := by
    refine Finset.single_le_sum (f:=fun a=>K.w a*f a) (fun a _=>?_) (Finset.mem_univ i)
    dsimp only
    rcases (K.nn a).eq_or_lt with he|ha
    · rw [←he,zero_mul]
    exact mul_nonneg ha.le (hf a ha)
  exact le_antisymm (nonpos_of_mul_nonpos_right (hh.trans h) hi) (hf i hi)

theorem supported_nn {f : ι → ℝ} (hf : ∀ i,0<K.w i → 0 ≤ f i) : 0 ≤ K.av f := by
  apply Finset.sum_nonneg
  intro i _
  rcases (K.nn i).eq_or_lt with he|hi
  · rw [←he,zero_mul]
  exact mul_nonneg hi.le (hf i hi)

namespace Extremal
variable {K} {t : ℝ} (h : Extremal K t)
include h
theorem reg : Regular K := cycle_regular K h.band h.exact_u
theorem rp : 0<K.r := by linarith only [h.band.lower]
theorem rate_pos : 0<rate t := h.rp.trans h.band.rate_gt

theorem dichotomy {i j : ι} (hi : 0<K.w i) (hj : 0<K.w j) (hw : K.W i j < 1) :
    K.p i j=K.r ∨ K.p i j=K.r*rate t := by
  let f := fun i j=>(1-K.W i j)*((K.r-K.p i j)*(K.p i j-K.r*rate t)^2)
  have hn : ∀ i,0<K.w i → ∀ j,0 ≤ f i j := by
    intro i hi j
    have hh := (p_bounds K.w K.W K.nn K.bounds i j).2
    rw [←K.p_eq,←K.d_eq,h.reg i hi] at hh
    exact mul_nonneg (sub_nonneg.mpr (K.bounds i j).2)
      (mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg _))
  have he : K.av (fun i=>K.av (f i)) ≤ 0 := by
    have hp:=dispersion K h.band h.reg
    rw [show K.u=(K.r-curve t)*K.r^2 from h.exact_u,sub_self,mul_zero] at hp
    exact hp
  have hv := support_vanish K (f:=fun i=>K.av (f i))
    (fun i hi=>K.av_nonneg (hn i hi)) he hi
  have hf:=K.vanish (hn i hi) hv hj
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (sub_pos.mpr hw).ne') with hc|hc
  · exact Or.inl (sub_eq_zero.mp hc).symm
  · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hc))

theorem binary {i j : ι} (hi : 0<K.w i) (hj : 0<K.w j) :
    K.W i j=0 ∨ K.W i j=1 := by
  rcases (K.bounds i j).2.eq_or_lt with e|e
  · exact .inr e
  have hp : 0<K.p i j := by
    rcases h.dichotomy hi hj e with eq|eq
    · exact eq.symm ▸ h.rp
    · rw [eq]; exact mul_pos h.rp h.rate_pos
  exact .inl ((mul_eq_zero.mp (K.p_edge i j)).resolve_right hp.ne')

theorem contains {i j : ι} (hi : 0<K.w i) (hc : K.p i j=K.r)
    {k : ι} (hk : 0<K.w k) : K.W i k ≤ K.W j k := by
  have hs : K.av (fun a=>K.W i a-K.W i a*K.W j a)=0 := by
    rw [K.av_sub]
    change K.d i-K.p i j=0
    rw [h.reg i hi,hc,sub_self]
  have hv:=K.vanish (f:=fun a=>K.W i a-K.W i a*K.W j a)
    (fun a=> sub_nonneg.mpr (mul_le_of_le_one_right (K.bounds i a).1 (K.bounds j a).2)) hs hk
  exact (sub_eq_zero.mp hv).le.trans (mul_le_of_le_one_left (K.bounds j k).1 (K.bounds i k).2)

theorem equivalent {i j : ι} (hi : 0<K.w i) (hj : 0<K.w j) :
    K.p i j=K.r ↔ ∀ k,0<K.w k → K.W i k=K.W j k := by
  constructor
  · intro hc k hk
    exact le_antisymm (h.contains hi hc hk) (h.contains hj (by rw [K.p_sym,hc]) hk)
  · intro he
    rw [←h.reg i hi]
    apply K.supported_eq
    intro k hk
    dsimp only
    rw [←he k hk]
    rcases h.binary hi hk with e|e <;> rw [e] <;> norm_num

end Extremal

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.Extremal.dichotomy
#print axioms L128.Paths.Plan.Extremal.binary
#print axioms L128.Paths.Plan.Extremal.equivalent
