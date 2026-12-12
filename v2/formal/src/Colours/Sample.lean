import Colours.Coins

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

abbrev Site (V Ω : Type*) := V × (Fin 6 → Ω)
abbrev Draw (V Ω : Type*) := Fin 6 → Site V Ω
abbrev Reader (V Ω : Type*) := Ω → V → V → Bool

def sample (w : V → ℝ) (p : Ω → ℝ) : Site V Ω → ℝ :=
  productLaw w (iid p 6)

def toss (B : Reader V Ω) (i : Fin 6) (u : V) (x : Site V Ω) : ℝ :=
  one (B (x.2 i) u x.1)

theorem sample_normalized (hw : Normalized w) (hp : Normalized p) : Normalized (sample w p) :=
  product_normalized hw (normalized_iid hp _)

theorem sample_fubini (w : V → ℝ) (p : Ω → ℝ) (F : Site V Ω → ℝ) :
    lawMean (sample w p) F = lawMean w (fun x=>lawMean (iid p 6) (fun u=>F (x,u))) :=
  fubini w (iid p 6) (fun x u=>F (x,u))

theorem sample_erase (hp : Normalized p) (w : V → ℝ) (F : V → ℝ) :
    lawMean (sample w p) (fun x=>F x.1)=lawMean w F := by
  rw [sample_fubini]
  simp only [lawMean_const (normalized_iid hp 6)]

theorem Coins.toss_mean (hp : Coins G A p B) (i : Fin 6) (x y : V) :
    lawMean (iid p 6) (fun u=>toss B i x (y,u))=A x y := by
  exact (single_mean (p:=fun _ : Fin 6=>p) (fun _=>hp.law) i
    (fun u=>one (B u x y))).trans (hp.mean x y)

theorem Coins.toss_pair (hp : Coins G A p B) {i j : Fin 6} (hne : i≠j) (x u y : V) :
    lawMean (iid p 6) (fun a=>toss B i x (y,a)*toss B j u (y,a))=A x y*A u y := by
  have H := double_mean (p:=fun _ : Fin 6=>p) (fun _=>hp.law) hne
    (fun z=>one (B z x y)) (fun z=>one (B z u y))
  exact H.trans (congrArg₂ (·*·) (hp.mean x y) (hp.mean u y))

theorem Coins.toss_deg (hp : Coins G A p B) (w : V → ℝ) (i : Fin 6) (x : V) :
    lawMean (sample w p) (toss B i x)=D A w x := by
  rw [sample_fubini]
  simp only [hp.toss_mean,D]

theorem Coins.toss_conditional (hp : Coins G A p B) (w : V → ℝ) (i : Fin 6)
    (x : V) (f : V → ℝ) :
    lawMean (sample w p) (fun y=>toss B i x y*f y.1) =
      lawMean w (fun y=>A x y*f y) := by
  rw [sample_fubini]
  simp only [mean_right,hp.toss_mean]

theorem Coins.toss_product (hp : Coins G A p B) (w : V → ℝ) {i j : Fin 6}
    (hne : i≠j) (x z : V) :
    lawMean (sample w p) (fun y=>toss B i x y*toss B j z y) =
      lawMean w (fun y=>A x y*A z y) := by
  rw [sample_fubini]
  simp only [hp.toss_pair hne]

/-- A position is tagged by one of three colours and a symmetric
boolean observation on each pair of positions. -/
structure View where
  col : Fin 6 → Fin 3
  adj : Fin 6 → Fin 6 → Bool

def view (χ : V → Fin 3) (B : Reader V Ω) (x : Draw V Ω) : View :=
  ⟨fun i=>χ (x i).1,fun i j=>B ((x (max i j)).2 (min i j)) (x i).1 (x j).1⟩

def View.order (v : View) (σ : Fin 6 → Fin 6) (τ : Fin 3 → Fin 3) : View :=
  ⟨fun i=>τ (v.col (σ i)),fun i j=>v.adj (σ i) (σ j)⟩

def View.ok (v : View) : Prop :=
  (∀ i j,v.adj i j=true → v.col i ≠ v.col j) ∧
  (∀ i j,v.adj i j=v.adj j i) ∧
  (∀ i j k,v.adj i j=true → v.adj j k=true → v.adj k i=false)

theorem valid (hp : Coins G A p B) (tf : TriangleFree G) (c : Proper G χ) (x : Draw V Ω) :
    (view χ B x).ok := by
  refine ⟨fun i j e=>c _ _ (hp.supported _ _ _ e),?_,?_⟩
  · intro i j
    simp only [view,max_comm i j,min_comm i j]
    exact hp.sym _ _ _
  · intro i j k hij hjk
    by_contra! h
    exact tf _ _ _ (hp.supported _ _ _ hij) (hp.supported _ _ _ hjk)
      (hp.supported _ _ _ (Bool.not_eq_false _|>.mp h))

end
section
def View.edge (v : View) (i j : Fin 6) : ℤ := if v.adj i j then 1 else 0
def View.label (v : View) (i : Fin 6) (j : Fin 3) : ℤ := if v.col i=j then 1 else 0
def View.equal (v : View) (i j : Fin 6) : ℤ := if v.col i=v.col j then 1 else 0

end
end L128.Colours
#print axioms L128.Colours.Coins.toss_mean
#print axioms L128.Colours.Coins.toss_pair
#print axioms L128.Colours.valid
