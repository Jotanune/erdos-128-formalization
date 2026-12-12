import Cubic.Wire

/- The physical hypotheses of a cubic rule can be checked on at most
   sixteen input masks and triples of compressed signatures. The checks
   include repetitions, invalid masks and the small-density extension. -/
namespace L128.Bound23.Cubic
open Erdos128 Host Flags Universal PSD Price Operator
set_option maxHeartbeats 1400000

def Rule.frame (a : Rule) : Bool :=
  a.f.test && decide (a.f.n=4 ∧ a.root ≤ a.f.n ∧
    1000*a.cut=23*a.H ∧ 500*a.cl ≤ 37*a.H ∧ 250*a.ch ≤ 21*a.H ∧
    59*a.H ≤ 200*a.lo.s ∧ a.lo.s < a.hi.s ∧ a.lo.zero=0 ∧ a.lo.one=0 ∧
    a.hi.zero*(a.hi.s-a.lo.s)= -a.hi.s*a.H ∧
    a.hi.one*(a.hi.s-a.lo.s)= (a.H-a.hi.s)*a.H)
def Rule.determine (a : Rule) : Bool :=
  (each a.n fun i => decide (0 ≤ look a.p i ∧ look a.p i ≤ a.H ∧
    look a.x i = 2*look a.p i - a.H ∧ |look a.x i| ≤ look a.tax i)) &&
  (each (2^a.f.n) fun j =>
    let i := a.f.id j
    decide (a.H - 2*(if j.testBit (a.root-1) then look a.p i else 0) ≤ look a.m i))
def Rule.triples (a : Rule) : Bool :=
  each a.n fun i => each a.n fun j => each a.n fun k =>
    decide (2*(tri a.hi.u a.n i j k-tri a.lo.u a.n i j k)=row a.D a.n i k+row a.D a.n j k ∧
      |six (a.error a.lo) i j k| ≤ 6*tri a.lo.err a.n i j k ∧
      |six (a.error a.hi) i j k| ≤ 6*tri a.hi.err a.n i j k)
def Rule.test (a : Rule) : Bool := a.frame && a.determine && a.triples

noncomputable section
open scoped Classical
variable {a : Rule} {V : Type*}

structure Sound (a : Rule) : Prop where
  shape : a.f.test = true
  four : a.f.n = 4
  pos : 0 < a.den
  threshold : (a.cut:ℝ) = b*a.den
  low : ∀ e, (a.lo.fixing e:ℝ)/a.den = 0
  high : ∀ e, (a.hi.fixing e:ℝ)/a.den =
    ((if e then 1 else 0) - (a.side a.hi).s)/((a.side a.hi).s-(a.side a.lo).s)
  c : a.pts.c ≤ 37/500
  ch : a.pts.h ≤ 21/250
  order : 59/200 ≤ (a.side a.lo).s ∧ (a.side a.lo).s < (a.side a.hi).s
  root : a.root ≤ a.f.n

theorem sound (h : a.frame = true) : Sound a := by
  simp only [Rule.frame,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hf,h4,hm,ht,hc,hd,hl,hu,hz,ho,hr,hs⟩ := h
  have hh : 0 < a.den := by
    simp only [Base.test,Bool.and_eq_true,decide_eq_true_eq] at hf
    unfold Rule.den Rule.H
    exact_mod_cast hf.1.1.2.1
  have h₀ : (59:ℝ)*a.den ≤ 200*a.lo.s := by unfold Rule.den; exact_mod_cast hl
  have h₁ : (a.lo.s:ℝ) < a.hi.s := by exact_mod_cast hu
  have h₂ : (a.lo.s:ℝ)/a.den < a.hi.s/a.den := (div_lt_div_iff_of_pos_right hh).mpr h₁
  refine ⟨hf,h4,hh,?_,?_,?_,?_,?_,⟨?_,h₂⟩,hm⟩
  · have eq : (1000:ℝ)*a.cut=23*a.den := by unfold Rule.den; exact_mod_cast ht
    unfold b
    linarith only [eq]
  · intro e;cases e <;> simp [Panel.fixing,hz,ho]
  · intro e
    dsimp only [Rule.side]
    rw [eq_div_iff (sub_pos.mpr h₂).ne']
    cases e
    · have eq : (a.hi.zero:ℝ)*(a.hi.s-a.lo.s)= -(a.hi.s:ℝ)*a.den := by
        unfold Rule.den; exact_mod_cast hr
      simp only [Panel.fixing,Bool.false_eq_true,if_false]
      field_simp
      rw [eq]
      ring
    · have eq : (a.hi.one:ℝ)*(a.hi.s-a.lo.s)= (a.den-a.hi.s)*a.den := by
        unfold Rule.den; exact_mod_cast hs
      simp only [Panel.fixing,if_true]
      field_simp
      rw [eq]
      ring
  · dsimp only [Rule.pts]
    rw [div_le_div_iff₀ hh (by norm_num)]
    rw [mul_comm]
    unfold Rule.den
    exact_mod_cast hc
  · dsimp only [Rule.pts]
    rw [div_le_div_iff₀ hh (by norm_num)]
    rw [mul_comm]
    unfold Rule.den
    exact_mod_cast hd
  · dsimp only [Rule.side]
    rw [div_le_div_iff₀ (by norm_num) hh,mul_comm (a.lo.s:ℝ)]
    exact h₀

def Rule.transfer (a : Rule) (G : SimpleGraph V) (r : ℕ → V) (v : V) :=
  a.f.id (rootWord a.f G r v)

theorem Sound.index (h : Sound a) (G : SimpleGraph V) (r : ℕ → V) (v : V) :
    a.transfer G r v < a.n := by
  have hf := h.shape
  simp only [Base.test,Bool.and_eq_true,decide_eq_true_eq,each_iff] at hf
  exact (hf.2 _ (mask_lt a.f G r v)).1

theorem physical_data (h : a.test = true) (G : SimpleGraph V) (r : ℕ → V) :
    Valid G (a.pts.pull (a.transfer G r)) ((a.side a.lo).pull (a.transfer G r))
      ((a.side a.hi).pull (a.transfer G r)) := by
  simp only [Rule.test,Bool.and_eq_true] at h
  obtain ⟨⟨hs,hg⟩,hk⟩ := h
  have hh := sound hs
  have hp := hh.pos
  have hv := hh.index G r
  simp only [Rule.determine,Bool.and_eq_true,decide_eq_true_eq,each_iff] at hg
  simp only [Rule.triples,decide_eq_true_eq,each_iff] at hk
  refine ⟨?_,?_,?_,?_,hh.c,hh.ch,hh.order,?_,?_,?_⟩
  · intro i
    obtain ⟨hl,hu,_⟩ := hg.1 _ (hv i)
    dsimp only [Data.pull,Rule.pts,Function.comp_apply]
    exact ⟨div_nonneg (by exact_mod_cast hl) hp.le,
      (div_le_one hp).mpr (by unfold Rule.den; exact_mod_cast hu)⟩
  · intro i
    have H := (hg.1 _ (hv i)).2.2.1
    dsimp only [Data.pull,Rule.pts,Function.comp_apply]
    rw [H,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,show (a.H:ℝ) = a.den from rfl]
    field_simp
    <;> ring
  · intro i
    have H := (hg.1 _ (hv i)).2.2.2
    dsimp only [Data.pull,Rule.pts,Function.comp_apply]
    rw [abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp]
    exact_mod_cast H
  · intro hm
    have hne : a.root ≠ 0 := by
      change a.mark = true at hm
      simpa only [Rule.mark,bne_iff_ne] using hm
    have hr := hh.root
    have hj : a.root-1 < a.f.n := by omega
    refine ⟨r (a.root-1),fun v => ?_⟩
    have H := hg.2 _ (mask_lt a.f G r v)
    simp only [bit _ _ _ _ hj] at H
    dsimp only [marked,Data.pull,Rule.pts,Function.comp_apply,Rule.transfer]
    split_ifs at H ⊢ with he
    · have K : a.den-2*look a.p (a.transfer G r v) ≤ (look a.m (a.transfer G r v):ℝ) := by
        unfold Rule.den Rule.transfer
        exact_mod_cast H
      field_simp
      exact div_le_div_of_nonneg_right K hp.le
    · simp only [mul_zero,sub_zero] at H ⊢
      rw [one_le_div hp]
      unfold Rule.den
      exact_mod_cast H
  · intro i j k
    exact six_real hp hh.threshold _ _ _ _ (hk _ (hv i) _ (hv j) _ (hv k)).2.1
  · intro i j k
    exact six_real hp hh.threshold _ _ _ _ (hk _ (hv i) _ (hv j) _ (hv k)).2.2
  · intro x y i hi
    have H := (hk _ (hv x) _ (hv y) i hi).1
    dsimp only [Data.pull,Side.pull,Rule.pts,Rule.side,Function.comp_apply]
    rw [← sub_div,← mul_div_assoc,← add_div]
    apply congrArg (· / a.den)
    exact_mod_cast H

end
end L128.Bound23.Cubic
#print axioms L128.Bound23.Cubic.sound
#print axioms L128.Bound23.Cubic.physical_data
