import Price.Trace
import Price.Atlas

/- Generic transport of real-valued conditional inequalities. The function
   on signatures is arbitrary. No coefficient values enter this lemma. -/
namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags Universal.Terminal
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type*} {G : SimpleGraph V} {w : V → ℝ}
variable {g d : ℕ} {σ : Equiv.Perm (Fin 8)} {X : Fin 8 → V} {f : Field}

def samplePair (G : SimpleGraph V) (r : ℕ → V) (p : V × V) : Tile :=
  ⟨rootMask 6 G r p.1,rootMask 6 G r p.2,0,0,decide (G.Adj p.1 p.2),false⟩
def samplePairs (G : SimpleGraph V) (r : ℕ → V) (p q : V × V) : Tile :=
  ⟨rootMask 4 G r p.1,rootMask 4 G r p.2,rootMask 4 G r q.1,rootMask 4 G r q.2,
    decide (G.Adj p.1 p.2),decide (G.Adj q.1 q.2)⟩

def takeSix (G : SimpleGraph V) (f : Field) (F : Tile → ℝ) (x : Fin 8 → V) : ℝ :=
  let r := extend (n:=6) (by decide) (Flags.first 2 x)
  if f.matches G r then F (samplePair G r (two (Flags.last 6 x))) else 0
def takeFour (G : SimpleGraph V) (f : Field) (F : Tile → ℝ) (x : Fin 8 → V) : ℝ :=
  let r := extend (n:=4) (by decide) (Flags.first 4 x)
  let y := Flags.last 4 x
  if f.matches G r then F (samplePairs G r (two (Flags.first 2 y)) (two (Flags.last 2 y))) else 0
def take (G : SimpleGraph V) (f : Field) (F : Tile → ℝ) :=
  if f.roots = 6 then takeSix G f F else takeFour G f F

def slots (X : Fin 8 → V) (σ : Equiv.Perm (Fin 8)) (n : ℕ) (i : ℕ) :=
  X (rootChoice σ n i)

theorem slots_adj {n : ℕ} (hn : n ≤ 8) (hr : Realizes G ∅ X g)
    (hs : ∀ i, (σ i).val = atPos d i.val)
    (i : ℕ) (hi : i < n) (j : Fin 8) :
    G.Adj (slots X σ n i) (X (σ j)) ↔ seen g d i j.val = true := by
  rw [slots,decoded_adj hr,chosen hn hs i hi j]

theorem slots_gate {n : ℕ} (hp : pass (edge f.edges) f.roots = true)
    (hn : f.roots = n) (hu : n ≤ 8)
    (hr : Realizes G ∅ X g) (hs : ∀ i, (σ i).val = atPos d i.val) :
    f.matches G (slots X σ n) ↔ head (seen g d) n = pattern f := by
  rw [← choice_gate hp hn hu hs]
  simp only [Field.matches,slots,decoded_adj hr]

theorem slots_mask {n : ℕ} (hu : n ≤ 6)
    (hr : Realizes G ∅ X g) (hs : ∀ i, (σ i).val = atPos d i.val) (j : Fin 8) :
    rootMask n G (slots X σ n) (X (σ j)) = col (seen g d) j.val n :=
  signature hu (fun i hi => slots_adj (by omega : n ≤ 8) hr hs i hi j)

theorem slots_bit (hr : Realizes G ∅ X g) (hs : ∀ i, (σ i).val = atPos d i.val)
    (i j : Fin 8) :
    decide (G.Adj (X (σ i)) (X (σ j))) = seen g d i.val j.val := by
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decoded_adj hr,seen_adj hs])

theorem take_ok (hp : pass (edge f.edges) f.roots = true)
    (hn : f.roots = 4 ∨ f.roots = 6)
    (hr : Realizes G ∅ X g) (hs : ∀ i, (σ i).val = atPos d i.val)
    (F : Tile → ℝ) :
    (if head (seen g d) f.roots = pattern f then F (tile (seen g d) f.roots) else 0) =
      take G f F (fun i => X (σ i)) := by
  rcases hn with hn|hn
  · have hh : extend (n:=4) (by decide) (Flags.first 4 fun i => X (σ i)) = slots X σ 4 :=
      congrArg (fun y : ℕ → Fin 8 => fun j => X (y j)) (root4 σ)
    rw [hn,take,if_neg (by omega : f.roots ≠ 6),takeFour]
    simp only [hh,slots_gate hp hn (by decide) hr hs]
    split_ifs
    · change _ = F (samplePairs G _ (X (σ 4),X (σ 5)) (X (σ 6),X (σ 7)))
      simp only [samplePairs,slots_mask (by decide : 4 ≤ 6) hr hs,slots_bit hr hs];rfl
    · rfl
  · have hh : extend (n:=6) (by decide) (Flags.first 2 fun i => X (σ i)) = slots X σ 6 :=
      congrArg (fun y : ℕ → Fin 8 => fun j => X (y j)) (root6 σ)
    rw [hn,take,if_pos hn,takeSix]
    simp only [hh,slots_gate hp hn (by decide) hr hs]
    split_ifs
    · change _ = F (samplePair G _ (X (σ 6),X (σ 7)))
      simp only [samplePair,slots_mask (by decide : 6 ≤ 6) hr hs,slots_bit hr hs];rfl
    · rfl

variable [Fintype V]
theorem transport (tf : TriangleFree G) (w : V → ℝ) (hp : pass (edge f.edges) f.roots = true)
    (hn : f.roots = 4 ∨ f.roots = 6) (F : Tile → ℝ) :
    ∑ i ∈ Finset.range book8.size, (plain tf).P w i * ((contents f i).map F).sum =
      40320 * lawMean (iid w 8) (take G f F) := by
  have H := (plain tf).symmetrize w (take G f F) (fun i => ((contents f i).map F).sum)
    (fun i _ x hx => selected (n:=f.roots) (g:=book8.get i) (k:=pattern f) F _
      (fun _ _ hs => take_ok hp hn hx hs F))
  rw [H]
  norm_num [Nat.factorial]

def onPairs (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (F : Tile → ℝ) :=
  lawMean (Flags.productLaw w w) (fun u =>
    lawMean (Flags.productLaw w w) (fun v => F (samplePairs G r u v)))
def onPair (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (F : Tile → ℝ) :=
  lawMean (Flags.productLaw w w) (fun u => F (samplePair G r u))

theorem conditional_four (hw : Normalized w) (h : f.roots = 4) (F : Tile → ℝ)
    (hu : ∀ r : ℕ → V, f.matches G r → 0 ≤ onPairs G w r F) :
    0 ≤ lawMean (iid w 8) (take G f F) := by
  rw [take,if_neg (by omega : f.roots ≠ 6),Flags.split_mean (a:=4) (b:=4)]
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg ((normalized_iid hw _).1 x)
  simp only [takeFour,first_append,last_append]
  let r := extend (n:=4) (by decide) x
  by_cases hh : f.matches G r
  · simp only [show f.matches G (extend (n:=4) (by decide) x) from hh,if_true]
    exact (hu r hh).trans_eq (sample_four hw (fun p q => F (samplePairs G r p q))).symm
  · simp only [show ¬ f.matches G (extend (n:=4) (by decide) x) from hh,if_false,
      lawMean_const (normalized_iid hw _),le_refl]

theorem conditional_six (hw : Normalized w) (h : f.roots = 6) (F : Tile → ℝ)
    (hu : ∀ r : ℕ → V, f.matches G r → 0 ≤ onPair G w r F) :
    0 ≤ lawMean (iid w 8) (take G f F) := by
  rw [take,if_pos h,Flags.split_mean (a:=6) (b:=2)]
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg ((normalized_iid hw _).1 x)
  simp only [takeSix,first_append,last_append]
  let r := extend (n:=6) (by decide) x
  by_cases hh : f.matches G r
  · simp only [show f.matches G (extend (n:=6) (by decide) x) from hh,if_true]
    exact (hu r hh).trans_eq (sample_two hw (fun p => F (samplePair G r p))).symm
  · simp only [show ¬ f.matches G (extend (n:=6) (by decide) x) from hh,if_false,
      lawMean_const (normalized_iid hw _),le_refl]

end
end L128.Bound23.Price
#print axioms L128.Bound23.Price.transport
#print axioms L128.Bound23.Price.conditional_four
#print axioms L128.Bound23.Price.conditional_six
