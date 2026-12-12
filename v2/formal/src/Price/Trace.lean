import Price.Match
namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags Bank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {f : Field} {q : Rule} {g d : ℕ} {u : Point} {σ : Equiv.Perm (Fin 8)}

theorem only_two (h : f.weighting = .one) (s : Tile) (u : Point) :
    charge f s u = raw f s u := by
  simp [charge,h,Weighting.mkQ,Weighting.firstM,Weighting.lastM]

theorem four_entry (hn : f.roots = 4) (hi : u.root-1 < 4)
    (hs : ∀ i, (σ i).val = atPos d i.val) :
    entries4 f (decoded g) (rootChoice σ 4) (Flags.last 4 σ) u =
      charge f (tile (seen g d) 4) u := by
  change extendBits u (decoded g) (portionBase f (decoded g) (rootChoice σ 4))
    (rootChoice σ 4) (f.index (decoded g) (rootChoice σ 4)) f.weighting
      (σ 4,σ 5) (σ 6,σ 7) = _
  rw [extendBits,obs hn (by decide) hi hs (by rfl) (by rfl)]
  simp only [charge,excess,portionBase,idx hn (by decide) hs]
  rfl

theorem root6 (σ : Equiv.Perm (Fin 8)) :
    extend (n:=6) (by decide) (Flags.first 2 σ) = rootChoice σ 6 := by
  funext i
  apply congrArg σ
  apply Fin.ext
  exact (Nat.mod_eq_of_lt ((Nat.mod_lt i (by decide : 0 < 6)).trans (by decide : 6 < 8))).symm

theorem root4 (σ : Equiv.Perm (Fin 8)) :
    extend (n:=4) (by decide) (Flags.first 4 σ) = rootChoice σ 4 := by
  funext i
  apply congrArg σ
  apply Fin.ext
  exact (Nat.mod_eq_of_lt ((Nat.mod_lt i (by decide : 0 < 4)).trans (by decide : 4 < 8))).symm

theorem sample_price (ht : q.test = true) (hc : Admissible q f) (hf : f.test = true)
    (hp : pass (edge f.edges) f.roots = true) (hs : ∀ i, (σ i).val = atPos d i.val) (t : ℝ) :
    (if head (seen g d) f.roots = pattern f then q.eval t (charge f (tile (seen g d) f.roots)) else 0)
      = sample8 f q (decoded g) t σ := by
  rcases Field.shape hf with ⟨hn,h⟩|hn
  · rw [hn,sample8,if_pos hn,sixValue,root6]
    simp only [choice_gate hp hn (by decide) hs]
    split_ifs
    · symm
      refine same_eval ht hc hf _ (fun u hi => ?_)
      rw [hn] at hi
      rw [only_two h]
      exact obs hn (by decide) hi hs (i := 6) (j := 7) rfl rfl
    · rfl
  · rw [hn,sample8,if_neg (by omega : f.roots ≠ 6),fourValue,root4]
    simp only [choice_gate hp hn (by decide) hs]
    split_ifs
    · symm
      refine same_eval ht hc hf _ (fun u hi => ?_)
      rw [hn] at hi
      exact four_entry hn hi hs
    · rfl

def contents (f : Field) (i : ℕ) := select f.roots (book8.get i) (pattern f) Even.perms

theorem eval_add (q : Rule) (t : ℝ) (F H : Point → ℝ) :
    q.eval t (fun u => F u + H u) = q.eval t F + q.eval t H := by
  unfold Rule.eval
  cases h : q.inner with
  | none => simp only [linear];ring
  | some v => obtain ⟨a,c,z⟩ := v; simp only [polar];ring

theorem eval_sum (q : Rule) (t : ℝ) (A : Tile → Point → ℝ) (xs : List Tile) :
    (xs.map (fun x => q.eval t (A x))).sum =
      q.eval t (fun u => (xs.map (fun x => A x u)).sum) := by
  induction xs with
  | nil =>
    unfold Rule.eval
    cases h : q.inner with
    | none => simp [linear]
    | some v => obtain ⟨a,c,z⟩ := v; simp [polar]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (eval_add _ _ _ _).symm

theorem trace (ht : q.test = true) (hc : Admissible q f) (hf : f.test = true)
    (hp : pass (edge f.edges) f.roots = true) (t : ℝ) (i : ℕ) :
    coefficient f q t i =
      q.eval t (fun u => ((contents f i).map (fun s => charge f s u)).sum) := by
  rw [← eval_sum]
  exact (selected (g:=book8.get i) (n:=f.roots) (k:=pattern f) _ _
    (fun d σ hs => sample_price ht hc hf hp hs t)).symm

end
end L128.Bound23.Price
#print axioms L128.Bound23.Price.sample_price
#print axioms L128.Bound23.Price.trace
