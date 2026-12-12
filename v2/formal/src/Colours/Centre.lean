import Colours.Threshold
import Colours.Spread

/-! The same threshold for a centre is retained under any permutation of the three colour names. -/
namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

def neighbour (A : V → V → ℝ) (w : V → ℝ) (v x : V) := w x*A v x
def codegree (A : V → V → ℝ) (w : V → ℝ) (v y : V) := D A (neighbour A w v) y
def totalDegree (A : V → V → ℝ) (w : V → ℝ) (v : V) := J A (neighbour A w v) w

structure Profile (A : V → V → ℝ) (w : V → ℝ) (χ : V → Fin 3)
    (θ : V → ℝ) : Prop where
  range : ∀ v, 0≤θ v ∧ θ v≤1
  axis : ∀ v, 0 ≤ (D A w v/2+cap/2-cap*θ v)*(D A w v+z w χ (χ v)-1/2)
  test : ∀ v (g : V → ℝ), (∀ y, 0≤g y ∧ g y≤1) →
    0 ≤ (rho A w/2-totalDegree A w v)/2-1/50+
      (1/2-D A w v)*(cap*θ v-cap/2)+
      lawMean (part w χ (χ v)) (fun y=>g y*
        (codegree A w v y-D A w y/2+cap/2-cap*θ v))

theorem same_reserve (c : Proper G χ) (h : Scene G w A) {v y : V}
    (hy : χ y=χ v) : D A (part w χ (χ v)) y=0 := by
  refine sum_eq_zero fun x _=>?_
  by_cases hx : χ x=χ v
  · rw [h.off y x (c.independent (χ v) y x hy hx),mul_zero]
  · simp [part,hx]

theorem root_threshold (h : Obstruction G w A) (c : Proper G χ) (v : V) :
    ∃ t : ℝ, (0≤t ∧ t≤1) ∧
      0 ≤ (D A w v/2+cap/2-cap*t)*(D A w v+z w χ (χ v)-1/2) ∧
      ∀ g : V → ℝ, (∀ y, 0≤g y ∧ g y≤1) →
        0 ≤ (rho A w/2-totalDegree A w v)/2-1/50+
        (1/2-D A w v)*(cap*t-cap/2)+
        lawMean (part w χ (χ v)) (fun y=>g y*
          (codegree A w v y-D A w y/2+cap/2-cap*t)) := by
  let P:=neighbour A w v
  let U:=part w χ (χ v)
  have hp (x : V) : 0≤P x:=mul_nonneg (h.hw.1 x) (h.lo v x)
  have hu (x : V) : 0≤U x:=part_nonneg h.hw χ (χ v) x
  have hf (x : V) : P x+U x ≤ w x := by
    by_cases hc : χ x=χ v
    · simp [P,U,part,neighbour,hc,h.off v x (fun e=>c v x e hc.symm)]
    · simpa only [P,U,part,if_neg hc,neighbour,add_zero] using
        mul_le_of_le_one_right (h.hw.1 x) (h.hi v x)
  have hi : Independent G U :=
    fun x y hx hy=>c.independent (χ v) x y (part_pos hx.ne') (part_pos hy.ne')
  have hz : E A P=0 := by
    refine E_zero h.toScene ?_
    have he (x : V) (hx : P x≠0) : G.Adj v x := by
      by_contra e
      exact hx (by simp [P,neighbour,h.off v x e])
    exact fun x y hx hy e=>h.tf v x y (he x hx) e (he y hy).symm
  have hd : mass P≤cap:=D_cap h v
  have hl : mass P≤1/2 := hd.trans (by unfold cap;norm_num)
  obtain ⟨T,ht,htc,base,bound⟩:=threshold h.toScene h.half
    (by unfold cap;norm_num) (D_cap h) (by norm_num : (0:ℝ)≤1/2) (by norm_num) hp hu hf hl
  have hc : 0<cap:=by unfold cap;norm_num
  have hT : cap*(T/cap)=T := mul_div_cancel₀ _ hc.ne'
  refine ⟨T/cap,⟨div_nonneg ht hc.le,(div_le_one hc).mpr htc⟩,?_,?_⟩
  · rw [hT]
    change 0 ≤ (mass P/2+cap/2-T)*(mass P+mass U-1/2)
    linarith only [bound hi hd]
  · intro g hg
    let f:=fun y=>U y*g y
    have hf' : Box U f := fun y=>⟨mul_nonneg (hu y) (hg y).1,mul_le_of_le_one_right (hu y) (hg y).2⟩
    have eq : lawMean f (fun y=>slope A w P U (1/2) cap y-T) =
        lawMean U (fun y=>g y*(codegree A w v y-D A w y/2+cap/2-T)) := by
      refine sum_congr rfl fun y _=>?_
      dsimp only [f,slope,codegree]
      by_cases hy : χ y=χ v
      · rw [show D A U y=0 from same_reserve c h.toScene hy]
        change U y*g y*(D A P y+0/2-1/2*D A w y+1/2*cap-T) =
          U y*(g y*(D A P y-D A w y/2+cap/2-T))
        ring
      · simp [U,part,hy]
    have H:=base f hf'
    rw [price,hz,eq] at H
    rw [hT]
    change 0 ≤ (E A w-J A P w)/2-1/50+
      (1/2-mass P)*(T-cap/2)+lawMean U (fun y=>g y*
        (codegree A w v y-D A w y/2+cap/2-T))
    linarith only [H]

theorem profile (h : Obstruction G w A) (c : Proper G χ) :
    ∃ θ, Profile A w χ θ := by
  choose θ good using root_threshold h c
  exact ⟨θ,fun v=>(good v).1,fun v=>(good v).2.1,fun v=>(good v).2.2⟩

theorem Profile.relabel {θ : V → ℝ} (p : Profile A w χ θ) (σ : Equiv.Perm (Fin 3)) :
    Profile A w (fun x=>σ (χ x)) θ := by
  have he (v:V) : part w (fun x=>σ (χ x)) (σ (χ v))=part w χ (χ v) := by
    funext y;simp [part]
  refine ⟨p.range,?_,?_⟩
  · intro v
    unfold z
    rw [he]
    exact p.axis v
  · intro v g hg
    rw [he]
    exact p.test v g hg

end
end L128.Colours
#print axioms L128.Colours.root_threshold
#print axioms L128.Colours.profile
#print axioms L128.Colours.Profile.relabel
