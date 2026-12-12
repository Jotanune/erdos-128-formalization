import Colours.Sample

/-! The observation on the unordered pair {i,j} is taken from the seed in row max(i,j), column min(i,j). A permutation of sites is accompanied by a permutation of this triangle of seed addresses. -/
namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

open L128.Flags
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

abbrev Rank := Fin 6
abbrev Pair := Rank×Rank
abbrev Order := Equiv.Perm Rank
abbrev Names := Equiv.Perm (Fin 3)

def arrange (i j : Rank) : Pair := (max i j,min i j)
def redirect (σ : Order) (x : Pair) : Pair :=
  if x.2≤x.1 then arrange (σ x.1) (σ x.2) else x

theorem arrange_sym (i j : Rank) : arrange i j=arrange j i := by
  simp only [arrange,max_comm i j,min_comm i j]

theorem redirect_arrange (σ : Order) (i j : Rank) :
    redirect σ (arrange i j)=arrange (σ i) (σ j) := by
  rcases le_total i j with h|h
  · rw [show arrange i j=(j,i) by exact Prod.ext (max_eq_right h) (min_eq_left h)]
    exact (if_pos h).trans (arrange_sym _ _)
  · rw [show arrange i j=(i,j) by exact Prod.ext (max_eq_left h) (min_eq_right h)]
    exact if_pos h

theorem redirect_inv (σ τ : Order) (h : ∀ i, τ (σ i)=i) (p : Pair) :
    redirect τ (redirect σ p)=p := by
  rcases p with ⟨i,j⟩
  by_cases e : j≤i
  · change redirect τ (if j≤i then arrange (σ i) (σ j) else (i,j))=(i,j)
    rw [if_pos e,redirect_arrange,h,h]
    exact Prod.ext (max_eq_left e) (min_eq_right e)
  · simp [redirect,e]

def pairEquiv (σ : Order) : Equiv.Perm Pair :=
  ⟨redirect σ,redirect σ.symm,redirect_inv _ _ σ.symm_apply_apply,redirect_inv _ _ σ.apply_symm_apply⟩

def seed (x : Draw V Ω) (u : Pair) := (x u.1).2 u.2

def reorder (σ : Order) (x : Draw V Ω) : Draw V Ω :=
  fun i=>((x (σ i)).1,fun j=>seed x (pairEquiv σ (i,j)))

omit [Fintype V] [Fintype Ω] in
theorem seed_reorder (σ : Order) (x : Draw V Ω) (u : Pair) :
    seed (reorder σ x) u=seed x (pairEquiv σ u) := rfl

omit [Fintype V] [Fintype Ω] in
theorem reorder_inv (σ τ : Order) (h : ∀ i, σ (τ i)=i) (x : Draw V Ω) :
    reorder τ (reorder σ x)=x := by
  funext i
  apply Prod.ext
  · change (x (σ (τ i))).1=_
    rw [h]
  · funext j
    change seed x (redirect σ (redirect τ (i,j)))=_
    rw [redirect_inv τ σ h]
    rfl

def drawEquiv (σ : Order) : Equiv.Perm (Draw V Ω) :=
  ⟨reorder σ,reorder σ.symm,reorder_inv _ _ σ.apply_symm_apply,reorder_inv _ _ σ.symm_apply_apply⟩

omit [Fintype V] [Fintype Ω] in
theorem view_reorder (x : Draw V Ω) (χ : V → Fin 3) (B : Reader V Ω) (σ : Order) (τ : Names) :
    view (fun v=>τ (χ v)) B (reorder σ x)=(view χ B x).order σ τ := by
  unfold view View.order
  congr 1
  funext i j
  change B (seed x (redirect σ (arrange i j))) (x (σ i)).1 (x (σ j)).1=_
  rw [redirect_arrange]
  rfl

omit [Fintype V] [Fintype Ω] in
theorem draw_law (w : V → ℝ) (p : Ω → ℝ) (x : Draw V Ω) :
    iid (sample w p) 6 x=(∏ i,w (x i).1)*(∏ u:Pair,p (seed x u)) := by
  simp only [iid,sample,productLaw,prod_mul_distrib,Fintype.prod_prod_type,seed]

omit [Fintype V] [Fintype Ω] in
theorem reorder_mass (σ : Order) (w : V → ℝ) (p : Ω → ℝ) (x : Draw V Ω) :
    iid (sample w p) 6 (reorder σ x) = iid (sample w p) 6 x := by
  rw [draw_law,draw_law]
  simp only [seed_reorder]
  exact congrArg₂ (·*·) (Equiv.prod_comp σ (fun i=>w (x i).1))
    (Equiv.prod_comp (pairEquiv σ) (fun u=>p (seed x u)))

theorem reorder_mean (σ : Order) (w : V → ℝ) (p : Ω → ℝ) (f : Draw V Ω → ℝ) :
    lawMean (iid (sample w p) 6) (fun x=>f (reorder σ x)) =
      lawMean (iid (sample w p) 6) f := by
  apply Fintype.sum_equiv (drawEquiv σ)
  intro x
  exact congrArg (·*f (reorder σ x)) (reorder_mass σ w p x).symm

end
end L128.Colours
#print axioms L128.Colours.view_reorder
#print axioms L128.Colours.reorder_mean
