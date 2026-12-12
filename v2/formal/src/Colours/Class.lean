import Colours.Intensity

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

def mask (χ : V → Fin 3) (i : Fin 3) (x : V) : ℝ := if χ x=i then 1 else 0
def part (w : V → ℝ) (χ : V → Fin 3) (i : Fin 3) (x : V) : ℝ := if χ x=i then w x else 0
def z (w : V → ℝ) (χ : V → Fin 3) (i : Fin 3) : ℝ := mass (part w χ i)
def e (A : V → V → ℝ) (w : V → ℝ) (χ : V → Fin 3) (i j : Fin 3) : ℝ :=
  J A (part w χ i) (part w χ j)
def flow (A : V → V → ℝ) (w : V → ℝ) (χ : V → Fin 3) (i : Fin 3) : ℝ :=
  J A (part w χ i) w

omit [Fintype V] in
theorem mask_part (w : V → ℝ) (χ : V → Fin 3) (i : Fin 3) (x : V) :
    w x*mask χ i x = part w χ i x := by simp [part,mask]

theorem mask_mass (w : V → ℝ) (χ : V → Fin 3) (i : Fin 3) :
    lawMean w (mask χ i) = z w χ i := by simp only [lawMean,mask_part,z,mass]

theorem mask_mean (w : V → ℝ) (χ : V → Fin 3) (i : Fin 3) (f : V → ℝ) :
    lawMean w (fun x=>mask χ i x*f x) = lawMean (part w χ i) f := by
  simp only [lawMean,←mul_assoc,mask_part]

theorem independent_cap (h : Obstruction G w A) (S : Set V) (hs : IndependentSet G S) :
    setMass w S ≤ cap := by
  unfold cap
  by_contra! h'
  obtain ⟨f,hf,he⟩ := independent_completion G h.tf h.hw _ (by linarith : 1/3≤setMass w S) S hs le_rfl
  have H := (h.half f hf).trans ((E_support h.toScene (fun i=>(hf.1 i).1)).trans he)
  rw [completionPsi,if_neg (by linarith : ¬ setMass w S ≤ 3/8)] at H
  split_ifs at H
  · have hh := mul_pos (show 0<setMass w S-2/5 by linarith)
      (show 0<setMass w S-1/10 by linarith)
    linarith
  · norm_num at H

theorem D_cap (h : Obstruction G w A) (x : V) : D A w x ≤ cap := by
  apply le_trans _ (independent_cap h {y | G.Adj x y} ?_)
  · unfold D lawMean setMass
    refine sum_le_sum fun y _=>?_
    by_cases ha : G.Adj x y
    · simpa only [Set.mem_setOf,ha,if_true] using mul_le_of_le_one_right (h.hw.1 y) (h.hi x y)
    · simp [ha,h.off x y ha]
  · intro y z hy hz h'
    exact h.tf x y z hy h' (G.symm hz)

omit [Fintype V] in
theorem Proper.independent (c : Proper G χ) (i : Fin 3) :
    IndependentSet G {x|χ x=i} := fun a b ha hb he=>c a b he (Eq.trans ha (Eq.symm hb))

theorem part_nonneg (hw : Normalized w) (χ : V → Fin 3) (i : Fin 3) (x : V) :
    0 ≤ part w χ i x := by
  unfold part
  split_ifs
  · exact hw.1 x
  · exact le_rfl

omit [Fintype V] in
theorem part_pos {i : Fin 3} {x : V} (h : part w χ i x ≠ 0) : χ x=i := by
  by_contra h'
  exact h (if_neg h')

theorem Proper.zero (c : Proper G χ) (h : Scene G w A) (i : Fin 3) :
    E A (part w χ i) = 0 := E_zero h (fun _ _ ha hb => c.independent i _ _ (part_pos ha) (part_pos hb))

theorem Proper.z_cap (c : Proper G χ) (h : Obstruction G w A) (i : Fin 3) :
    z w χ i ≤ 2/5 := by
  simpa only [setMass,Set.mem_setOf,cap,z,mass,part] using independent_cap h _ (c.independent i)

def Suite (i j k : Fin 3) : Prop := i≠j ∧ i≠k ∧ j≠k

variable {i j k : Fin 3}
theorem Suite.left (p : Suite i j k) : Suite j k i := ⟨p.2.2,p.1.symm,p.2.1.symm⟩
theorem Suite.swap (p : Suite i j k) : Suite j i k := ⟨p.1.symm,p.2.2,p.2.1⟩
theorem Suite.right (p : Suite i j k) : Suite i k j := ⟨p.2.1,p.1,p.2.2.symm⟩
theorem Suite.total (p : Suite i j k) (t : Fin 3) : t=i ∨ t=j ∨ t=k := by
  obtain ⟨_,_,_⟩ := p
  omega

omit [Fintype V] in
theorem Suite.parts (p : Suite i j k) (w : V → ℝ) (χ : V → Fin 3) :
    (fun x=>part w χ i x + part w χ j x + part w χ k x)=w := by
  funext x
  rcases p.total (χ x) with h|h|h <;>
      simp only [part,h,p.1,p.2.1,p.2.2,p.1.symm,p.2.1.symm,p.2.2.symm,if_true,if_false,add_zero,zero_add]

theorem Suite.mass (p : Suite i j k) (hw : Normalized w) (χ : V → Fin 3) :
    z w χ i+z w χ j+z w χ k=1 := by
  have H : L128.Colours.mass w=1 := hw.2
  simpa only [mass_add,z,H] using (congrArg L128.Colours.mass (p.parts w χ)).trans H

theorem Suite.z_lower (p : Suite i j k) (c : Proper G χ) (h : Obstruction G w A) :
    1/5 ≤ z w χ i := by
  linarith only [c.z_cap h j,c.z_cap h k,p.mass h.hw χ]

theorem Suite.flow_eq (p : Suite i j k) (c : Proper G χ) (h : Scene G w A) :
    flow A w χ i=e A w χ i j+e A w χ i k := by
  have hs := congrArg (fun x=>J A x (part w χ i)) (p.parts w χ)
  dsimp only at hs
  rw [J_add,J_add,J_sym h (part w χ j),J_sym h (part w χ k),J_sym h w] at hs
  have hi := c.zero h i
  unfold E at hi
  unfold flow e
  linarith only [hs,hi]

theorem Suite.rho_eq (p : Suite i j k) (c : Proper G χ) (h : Scene G w A) :
    rho A w=2*(e A w χ i j+e A w χ i k+e A w χ j k) := by
  have hs := congrArg (fun x=>J A x w) (p.parts w χ)
  dsimp only at hs
  rw [J_add,J_add] at hs
  change flow A w χ i+flow A w χ j+flow A w χ k=rho A w at hs
  rw [p.flow_eq c h,p.left.flow_eq c h,p.left.left.flow_eq c h] at hs
  unfold e at *
  rw [J_sym h (part w χ j) (part w χ i),J_sym h (part w χ k) (part w χ j),
    J_sym h (part w χ k) (part w χ i)] at hs
  linarith only [hs]

end
end L128.Colours
#print axioms L128.Colours.independent_cap
#print axioms L128.Colours.D_cap
#print axioms L128.Colours.Suite.mass
#print axioms L128.Colours.Suite.rho_eq
