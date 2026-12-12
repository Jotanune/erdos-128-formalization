import Colours.Class

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

variable {i j k : Fin 3}

theorem extend_two (h : i ≠ j) : ∃ k, Suite i j k := by
  by_cases a : i≠0 ∧ j≠0
  · exact ⟨0,h,a⟩
  by_cases b : i≠1 ∧ j≠1
  · exact ⟨1,h,b⟩
  exact ⟨2,h,by constructor <;> omega⟩

theorem extend_one (i : Fin 3) : ∃ j k, Suite i j k := by
  by_cases a : i = 0
  · subst i; exact ⟨1,2,by unfold Suite;decide⟩
  exact ⟨0,extend_two a⟩

theorem sample_half (h : Obstruction G w A) (c : Proper G χ)
    (hh : i≠j) {r : V → ℝ} (hr : ∀ x,0 ≤ r x ∧ r x ≤ 1)
    (hm : z w χ i+lawMean (part w χ j) r=1/2) :
    1/50 ≤ lawMean (part w χ j) (fun x=>r x*D A (part w χ i) x) := by
  let L:=part w χ i
  let R:=fun x=>part w χ j x*r x
  have hf : PhysicalHalf w (fun x=>L x+R x) := by
    refine ⟨fun x=>?_,?_⟩
    · have hp := h.hw.1 x
      by_cases hx : χ x=i
      · simp [L,R,part,hx,hh,hp]
      by_cases hy : χ x=j
      · simpa only [L,R,part,if_neg hx,if_pos hy,zero_add] using
          And.intro (mul_nonneg hp (hr x).1) (mul_le_of_le_one_right hp (hr x).2)
      · simp [L,R,part,hx,hy,hp]
    · rw [sum_add_distrib]
      exact hm
  have er : E A R = 0 := by
    refine E_zero h.toScene ?_
    intro x y hx hy
    exact c.independent j x y (part_pos (left_ne_zero_of_mul hx)) (part_pos (left_ne_zero_of_mul hy))
  have hl : E A L=0 := c.zero h.toScene i
  have he := h.half _ hf
  rw [E_add h.toScene,hl,er,zero_add,add_zero,J_sym h.toScene] at he
  simpa only [R,L,J,lawMean,mul_assoc] using he

theorem pair_slack (h : Obstruction G w A) (c : Proper G χ) (hh : i ≠ j) :
    0 ≤ (1/2-z w χ i)*e A w χ i j-z w χ j/50 := by
  obtain ⟨k,p⟩:=extend_two hh
  let q:=(1/2-z w χ i)/z w χ j
  have hp : 0 < z w χ j := by linarith only [p.left.z_lower c h]
  have hq : 0≤q ∧ q≤1 := by
    refine ⟨div_nonneg (by linarith only [c.z_cap h i]) hp.le,(div_le_one hp).mpr ?_⟩
    linarith only [p.mass h.hw χ,c.z_cap h k]
  have eq : z w χ j*q=1/2-z w χ i := mul_div_cancel₀ _ hp.ne'
  have hm : z w χ i+lawMean (part w χ j) (fun _=>q)=1/2 := by
    rw [mean_const]
    change z w χ i + z w χ j*q=1/2
    linarith
  have he := sample_half h c hh (fun _=>hq) hm
  rw [lawMean_smul] at he
  change 1/50≤q*J A (part w χ j) (part w χ i) at he
  rw [J_sym h.toScene] at he
  have hl:=mul_le_mul_of_nonneg_left he hp.le
  rw [←mul_assoc,eq] at hl
  unfold e
  linarith only [hl]

theorem exchange (h : Obstruction G w A) (c : Proper G χ)
    (hh : i≠j) (hg : ∀ x, 0≤g x ∧ g x≤1)
    {t : ℝ} (ht : 0≤t)
    (ho : t*z w χ j≤1/2-z w χ i)
    (hu : 1/2-z w χ i≤(1-t)*z w χ j) :
    0 ≤ (1/2-z w χ i)*e A w χ i j-z w χ j/50+
      t*lawMean (part w χ j) (fun x=>g x*(e A w χ i j-z w χ j*D A (part w χ i) x)) := by
  obtain ⟨k,p⟩:=extend_two hh
  let m:=z w χ j
  let a:=z w χ i
  let b:=lawMean (part w χ j) g
  let q:=(1/2-a+t*b)/m
  have hm : 0<m := by unfold m;linarith only [p.left.z_lower c h]
  have hb : 0≤b := sum_nonneg fun x _=>mul_nonneg (part_nonneg h.hw χ j x) (hg x).1
  have hbm : b ≤ m := sum_le_sum fun x _=>mul_le_of_le_one_right (part_nonneg h.hw χ j x) (hg x).2
  have htq : t≤q := (le_div_iff₀ hm).mpr <| by
    change t*m≤1/2-a at ho
    linarith only [ho,mul_nonneg ht hb]
  have hq : q≤1 := (div_le_one hm).mpr <| by
    change 1/2-a≤(1-t)*m at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hbm ht]
  let r:=fun x=>q-t*g x
  have hr (x : V) : 0≤r x ∧ r x≤1 :=
    ⟨sub_nonneg.mpr ((mul_le_of_le_one_right ht (hg x).2).trans htq),
      (sub_le_self _ (mul_nonneg ht (hg x).1)).trans hq⟩
  have eq : m*q=1/2-a+t*b := mul_div_cancel₀ _ hm.ne'
  have hv : z w χ i+lawMean (part w χ j) r=1/2 := by
    unfold r
    rw [lawMean_sub,lawMean_smul,mean_const]
    change a+(m*q-t*b)=1/2
    linarith only [eq]
  have he:=sample_half h c hh hr hv
  simp only [r,sub_mul,mul_assoc,lawMean_sub,lawMean_smul] at he
  have hl:=mul_le_mul_of_nonneg_left he hm.le
  rw [mul_sub,←mul_assoc m q,eq] at hl
  have hs : lawMean (part w χ j) (D A (part w χ i))=e A w χ i j := J_sym h.toScene _ _
  rw [hs] at hl
  have es (x : V) : g x*(e A w χ i j-z w χ j*D A (part w χ i) x)=
      g x*e A w χ i j-m*(g x*D A (part w χ i) x) := by unfold m;ring
  simp only [es,lawMean_sub,mean_right,lawMean_smul]
  unfold b a m at hl
  unfold m
  linarith only [hl]

theorem tangent (h : Obstruction G w A) (c : Proper G χ) (i : Fin 3) :
    18*z w χ i-2+60*(z w χ i-1/3)^2 ≤ 50*flow A w χ i := by
  obtain ⟨j,k,p⟩:=extend_one i
  have he:(1-z w χ i)≤50*(1/2-z w χ i)*flow A w χ i := by
    rw [p.flow_eq c h.toScene]
    linarith only [pair_slack h c p.1,pair_slack h c p.2.1,p.mass h.hw χ]
  have hm : 0 < 1/2-z w χ i := by linarith only [c.z_cap h i]
  apply le_of_mul_le_mul_left _ hm
  have hh:=mul_nonneg (sub_nonneg.mpr (p.z_lower c h)) (sq_nonneg (z w χ i-1/3))
  linarith only [he,hh]

end
end L128.Colours
#print axioms L128.Colours.pair_slack
#print axioms L128.Colours.exchange
#print axioms L128.Colours.tangent
