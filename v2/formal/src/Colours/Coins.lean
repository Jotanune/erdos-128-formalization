import Colours.Intensity

/-! A finite random symmetric bit of any prescribed intensity. Each pair of sample positions receives a separate independent copy. -/
namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 145000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

open L128.Flags

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

def jointLaw (p : I → Ω → ℝ) (x : I → Ω) : ℝ := ∏ i,p i (x i)

variable [DecidableEq I]

theorem normalized_joint {p : I → Ω → ℝ} (h : ∀ i, Normalized (p i)) :
    Normalized (jointLaw p) := by
  refine ⟨fun x=>prod_nonneg fun i _=>(h i).1 _,?_⟩
  unfold jointLaw
  rw [←Fintype.prod_sum (κ:=fun _ : I=>Ω) p]
  simp [fun i=>(h i).2]

theorem joint_density (p f : I → Ω → ℝ) :
    lawMean (jointLaw p) (fun x=>∏ i,f i (x i)) =
      ∏ i,lawMean (p i) (f i) := by
  unfold lawMean jointLaw
  simp only [←prod_mul_distrib]
  exact (Fintype.prod_sum (κ:=fun _ : I=>Ω) (fun i z=>p i z*f i z)).symm

theorem single_mean {p : I → Ω → ℝ} (h : ∀ i, Normalized (p i))
    (i : I) (f : Ω → ℝ) :
    lawMean (jointLaw p) (fun x=>f (x i)) = lawMean (p i) f := by
  let F:=fun j z=>if j=i then f z else (1:ℝ)
  have he (x : I → Ω) : (∏ j,F j (x j))=f (x i) := by simp [F]
  have hg (j : I) : lawMean (p j) (F j)=if j=i then lawMean (p i) f else 1 := by
    by_cases hj : j=i
    · simp [hj,F]
    · simp [hj,F,lawMean_const (h j)]
  simpa only [he,hg,prod_ite_eq',mem_univ,if_true] using joint_density p F

theorem double_mean {p : I → Ω → ℝ} (h : ∀ i, Normalized (p i))
    {i j : I} (hne : i≠j) (f g : Ω → ℝ) :
    lawMean (jointLaw p) (fun x=>f (x i)*g (x j)) = lawMean (p i) f*lawMean (p j) g := by
  let F:=fun k z=>(if k=i then f z else 1)*(if k=j then g z else 1)
  have he (x : I → Ω) : (∏ k,F k (x k))=f (x i)*g (x j) := by
    simp only [F,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
  have hg (k : I) : lawMean (p k) (F k)=
      (if k=i then lawMean (p i) f else 1)*(if k=j then lawMean (p j) g else 1) := by
    by_cases hi : k=i
    · simp [hi,hne,F]
    by_cases hj : k=j
    · simp [hj,hne.symm,F]
    · simp [hi,hj,F,lawMean_const (h k)]
  simpa only [he,hg,prod_mul_distrib,prod_ite_eq',mem_univ,if_true] using joint_density p F

def one (b : Bool) : ℝ := if b then 1 else 0

structure Coins (G : SimpleGraph V) (A : V → V → ℝ) (p : Ω → ℝ)
    (read : Ω → V → V → Bool) : Prop where
  law : Normalized p
  supported : ∀ z i j, read z i j=true → G.Adj i j
  sym : ∀ z i j, read z i j=read z j i
  mean : ∀ i j, lawMean p (fun z=>one (read z i j))=A i j

def ordered (x y : V) : V×V :=
  if Fintype.equivFin V x ≤ Fintype.equivFin V y then (x,y) else (y,x)

theorem ordered_sym (x y : V) : ordered x y=ordered y x := by
  unfold ordered
  rcases lt_trichotomy (Fintype.equivFin V x) (Fintype.equivFin V y) with l|l|l
  · rw [if_pos l.le,if_neg l.not_ge]
  · rw [(Fintype.equivFin V).injective l]
  · rw [if_pos l.le,if_neg l.not_ge]

theorem exists_coins (h : Scene G w A) :
    ∃ (p : (V×V → Bool) → ℝ) (read : (V×V → Bool) → V → V → Bool), Coins G A p read := by
  let sel (x : V×V) (b : Bool) : ℝ := if b then A x.1 x.2 else 1-A x.1 x.2
  have hn (x : V×V) : Normalized (sel x) := by
    constructor
    · intro b
      cases b
      · exact sub_nonneg.mpr (h.hi _ _)
      · exact h.lo _ _
    · simp [sel,Fintype.sum_bool] <;> ring
  let read (z : V×V → Bool) (x y : V) := if G.Adj x y then z (ordered x y) else false
  refine ⟨jointLaw sel,read,normalized_joint hn,?_,?_,?_⟩
  · intro z i j e
    by_contra ht
    simp [read,ht] at e
  · intro z i j
    unfold read
    rw [G.adj_comm i j,ordered_sym i j]
  · intro i j
    by_cases ht : G.Adj i j
    · simp only [read,ht,if_true,single_mean hn (ordered i j) one]
      simp [lawMean,Fintype.sum_bool,sel,one]
      unfold ordered
      split_ifs
      · rfl
      · exact h.sym _ _
    · simp [read,ht,h.off i j ht,lawMean_const (normalized_joint hn),one]

end
end L128.Colours
#print axioms L128.Colours.single_mean
#print axioms L128.Colours.double_mean
#print axioms L128.Colours.exists_coins
