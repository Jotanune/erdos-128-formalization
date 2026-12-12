import Colours.Coins

/-! A separate coin for each unordered pair of positions, including repeated draws. -/
namespace L128.Density
open Erdos128 Finset L128.Colours L128.Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ}

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

abbrev Rank := Fin 8
abbrev Site (V Ω : Type*) := V × (Rank → Ω)
abbrev Draw (V Ω : Type*) := Rank → Site V Ω
abbrev Reader (V Ω : Type*) := Ω → V → V → Bool
abbrev View := Rank → Rank → Bool
abbrev Bill := View → ℤ

def sample (w : V → ℝ) (p : Ω → ℝ) : Site V Ω → ℝ :=
  productLaw w (iid p 8)

theorem sample_normalized (hw : Normalized w) (hp : Normalized p) : Normalized (sample w p) :=
  product_normalized hw (normalized_iid hp _)

theorem sample_fubini (w : V → ℝ) (p : Ω → ℝ) (F : Site V Ω → ℝ) :
    lawMean (sample w p) F = lawMean w (fun x=>lawMean (iid p 8) (fun u=>F (x,u))) :=
  fubini w (iid p 8) (fun x u=>F (x,u))

def view (B : Reader V Ω) (x : Draw V Ω) : View :=
  fun i j=>B ((x (max i j)).2 (min i j)) (x i).1 (x j).1

def Clean (v : View) : Prop :=
  (∀ i, v i i=false) ∧
  (∀ i j,v i j=v j i) ∧
  (∀ i j k,v i j=true → v j k=true → v k i=false)

theorem valid (hp : Coins G A p B) (tf : TriangleFree G) (x : Draw V Ω) :
    Clean (view B x) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    by_contra! h
    exact G.loopless _ (hp.supported _ _ _ (Bool.not_eq_false _|>.mp h))
  · intro i j
    simp only [view,max_comm i j,min_comm i j]
    exact hp.sym _ _ _
  · intro i j k hij hjk
    by_contra! h
    exact tf _ _ _ (hp.supported _ _ _ hij) (hp.supported _ _ _ hjk)
      (hp.supported _ _ _ (Bool.not_eq_false _|>.mp h))

structure Stage (G : SimpleGraph V) (w : V → ℝ) (A : V → V → ℝ)
    (p : Ω → ℝ) (B : Reader V Ω) : Prop extends Scene G w A where
  large : High A w (1/50)
  low : rho A w ≤ 7751/40000
  coin : Coins G A p B

theorem Stage.norm (h : Stage G w A p B) :
    Normalized (sample w p) := sample_normalized h.hw h.coin.law

def Earns (w : V → ℝ) (p : Ω → ℝ) (B : Reader V Ω) (q : Bill) : Prop :=
  0 ≤ lawMean (iid (sample w p) 8) (fun x=>(q (view B x):ℝ))

theorem Earns.add {f g : Bill} (a : Earns w p B f) (b : Earns w p B g) :
    Earns w p B (fun v=>f v+g v) := by
  unfold Earns
  simp only [Int.cast_add,lawMean_add]
  exact add_nonneg a b

theorem mean_nonnegative {I : Type*} [Fintype I] {m f : I → ℝ}
    (h : Normalized m) (hh : ∀ i, 0≤f i) : 0 ≤ lawMean m f :=
  sum_nonneg fun i _=>mul_nonneg (h.1 i) (hh i)

end
end L128.Density
#print axioms L128.Density.valid
#print axioms L128.Density.Stage.norm
#print axioms L128.Density.Earns.add
