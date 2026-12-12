import Bound23.EightSlots
namespace L128.Bound23
open Erdos128 Host Host.Plain Universal Universal.Terminal Flags Bank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {U V : Type*} {G : SimpleGraph V} {H : SimpleGraph U}
variable {φ : U → V} {f : Field} {q : Rule} {t : ℝ}

def decoded (g : ℕ) : SimpleGraph (Fin 8) where
  Adj i j := edge g i j = true ∧ edge g j i = true ∧ i ≠ j
  symm := fun _ _ h => ⟨h.2.1,h.1,Ne.symm h.2.2⟩
  loopless := fun _ h => h.2.2 rfl

theorem decoded_adj {x : Fin 8 → V} {g : ℕ} (hr : Realizes G ∅ x g)
    (i j : Fin 8) : G.Adj (x i) (x j) ↔ (decoded g).Adj i j := by
  constructor
  · intro h
    exact ⟨(hr.2 i j).mpr h,(hr.2 j i).mpr h.symm,fun he => h.ne (congrArg x he)⟩
  · exact fun h => (hr.2 i j).mp h.1

theorem transform (h : ∀ i j, G.Adj (φ i) (φ j) ↔ H.Adj i j)
    (f : Field) (q : Rule) (t : ℝ) (x : Fin 8 → U) :
    sample8 f q G t (fun j => φ (x j)) = sample8 f q H t x := by
  have mask (r : ℕ → U) (v : U) :
      f.index G (fun i => φ (r i)) (φ v) = f.index H r v := by
    simp only [Field.index,rootMask,incidence,h]
  have gate (r : ℕ → U) :
      f.matches G (fun i => φ (r i)) ↔ f.matches H r := by
    simp only [Field.matches,h]
  have val (r : ℕ → U) (v : U) : portionBase f G (fun i => φ (r i)) (φ v) =
      portionBase f H r v := by rw [portionBase,portionBase,mask]
  have obs (r : ℕ → U) (a b : U) (u : Point) :
      u.observation G (portionBase f G fun i => φ (r i)) (fun i => φ (r i)) (φ a,φ b) =
      u.observation H (portionBase f H r) r (a,b) := by
    simp only [Point.observation,edgeMoment,excess,marked,h,val]
  have obs4 (r : ℕ → U) (a b c d : U) (u : Point) :
      extendBits u G (portionBase f G fun i => φ (r i)) (fun i => φ (r i))
        (f.index G fun i => φ (r i)) f.weighting (φ a,φ b) (φ c,φ d) =
      extendBits u H (portionBase f H r) r (f.index H r) f.weighting (a,b) (c,d) := by
    simp only [extendBits,obs,mask,excess,val]
  unfold sample8
  by_cases hn : f.roots = 6
  · rw [if_pos hn,if_pos hn]
    let r := extend (n:=6) (by decide) (Flags.first 2 x)
    let y : Fin 2 → U := Flags.last 6 x
    have hh : entries6 f G (fun i => φ (r i)) (fun j => φ (y j)) = entries6 f H r y := by
      funext u
      exact obs r (y 0) (y 1) u
    change (if f.matches G (fun i => φ (r i)) then q.eval t
      (entries6 f G (fun i => φ (r i)) (fun j => φ (y j))) else 0) =
        if f.matches H r then q.eval t (entries6 f H r y) else 0
    simp only [gate,hh]
  · rw [if_neg hn,if_neg hn]
    let r := extend (n:=4) (by decide) (Flags.first 4 x)
    let y : Fin 4 → U := Flags.last 4 x
    have hh : entries4 f G (fun i => φ (r i)) (fun j => φ (y j)) = entries4 f H r y := by
      funext u
      exact obs4 r (y 0) (y 1) (y 2) (y 3) u
    change (if f.matches G (fun i => φ (r i)) then q.eval t
      (entries4 f G (fun i => φ (r i)) (fun j => φ (y j))) else 0) =
        if f.matches H r then q.eval t (entries4 f H r y) else 0
    simp only [gate,hh]

def coefficient (f : Field) (q : Rule) (t : ℝ) (i : ℕ) :=
  ∑ σ : Equiv.Perm (Fin 8), sample8 f q (decoded (book8.get i)) t σ

variable [Fintype V] {w : V → ℝ}

theorem permutation_receipt (tf : TriangleFree G) (hw : Normalized w)
    (hf : f.test = true) (hc : Admissible q f) (t : ℝ) :
    ∑ i ∈ Finset.range book8.size, (plain tf).P w i * coefficient f q t i =
      40320 * f.rooted G w q t := by
  have H := (plain tf).symmetrize w (sample8 f q G t) (coefficient f q t)
    (by intro i _ x hx
        refine Finset.sum_congr rfl ?_
        intro σ _
        exact (transform (decoded_adj hx) f q t σ).symm)
  rw [sample8_mean hf hc G hw] at H
  rw [H]
  norm_num [Nat.factorial]

theorem direct_coefficients (hq : q ∈ direct)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (ht : 0 ≤ t) (hu : t ≤ 1) (he : density G w = linear t (q.lo/10000) (q.hi/10000)) :
    0 ≤ ∑ i ∈ Finset.range book8.size, (plain tf).P w i * coefficient (table q.f) q t i := by
  rw [permutation_receipt tf hw (table_ok q.f).1 (act_attached hq)]
  exact mul_nonneg (by norm_num) (direct_charge hq tf hw ce ht hu he)

end
end L128.Bound23
#print axioms L128.Bound23.transform
#print axioms L128.Bound23.permutation_receipt
#print axioms L128.Bound23.direct_coefficients
