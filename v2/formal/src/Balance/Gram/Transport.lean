import Balance.Gram.Positive
import Verify.Permutations

/-! Symmetrization of one, three and five common positions. All sums
use ordered pairs of wings, including both orders off the diagonal. -/
namespace L128.Balance.Gram
open Erdos128 Host Flags
open scoped Classical
open L128.Bound23.Even (indicator)
variable {V : Type*} {r k : Nat} {d : Booklet} {ps : List Nat}

def entry (r k : Nat) (d : Booklet) (g i : Nat) : Int :=
  observe r k d (edge g) (fun j => atPos i j.val)

def aggregate (ps : List Nat) (f : Nat → Int) : Int :=
  ps.foldl (fun u i => u + f i) 0

theorem aggregate_eq (ps : List Nat) (f : Nat → Int) :
    aggregate ps f = (ps.map f).sum := by
  rw [List.sum_eq_foldl,List.foldl_map]
  rfl

theorem sum_over (ps : List Nat) (f : Nat → Int) :
    (aggregate ps f:ℝ) = ∑ i : Fin ps.length, (f (ps.get i):ℝ) := by
  rw [aggregate_eq]
  induction ps with
  | nil => simp
  | cons i ps ih =>
    refine Eq.trans ?_ (Fin.sum_univ_succ (n:=ps.length)
      (fun j => (f ((i::ps).get j):ℝ))).symm
    rw [List.map_cons,List.sum_cons,Int.cast_add,ih]
    rfl

variable {G : SimpleGraph V} {s : Set V} {b : Book}

theorem host_entry {g : Nat}
    (hc : complete (r+(k+k)) ps = true)
    {x : Fin (r+(k+k)) → V} (hx : Realizes G s x g) :
    (aggregate ps (entry r k d g):ℝ) =
      ∑ σ : Equiv.Perm (Fin (r+(k+k))),
        (observe r k d (indicator G) (fun i => x (σ i)):ℝ) := by
  obtain ⟨e,he⟩ := bijection hc
  rw [sum_over]
  apply Fintype.sum_equiv e
  intro i
  have E : entry r k d g (ps.get i) =
      observe r k d (indicator G) (fun j => x (e i j)) := by
    refine observation_map _ _ ?_
    intro u v
    dsimp only
    rw [← he i u,← he i v]
    apply Bool.eq_iff_iff.mpr
    rw [indicator,decide_eq_true_eq]
    exact hx.2 _ _
  rw [E]

variable [Fintype V] {w : V → ℝ}
theorem Booklet.Valid.transfer (hd : d.Valid)
    (hc : complete (r+(k+k)) ps = true)
    (c : Chart G s b (r+(k+k))) (hw : Normalized w) :
    0 ≤ ∑ t ∈ Finset.range b.size, c.P w t *
      (aggregate ps (entry r k d (b.get t)):ℝ) := by
  let F (x : Fin (r+(k+k)) → V) : ℝ := observe r k d (indicator G) x
  let b₀ (t : Nat) : ℝ := aggregate ps (entry r k d (b.get t))
  have H := c.symmetrize w F b₀ (fun _ _ _ hx => host_entry hc hx)
  exact H.symm ▸ mul_nonneg (Nat.cast_nonneg _) (hd.mean hw r k G)

def atom (a b c : Booklet) (g i : Nat) : Int :=
  entry 1 3 a g i + entry 3 2 b g i + entry 5 1 c g i

theorem all_orders (ps : List Nat) (a b c : Booklet) (g : Nat) :
    aggregate ps (atom a b c g) = aggregate ps (entry 1 3 a g) +
      aggregate ps (entry 3 2 b g) + aggregate ps (entry 5 1 c g) := by
  simp only [aggregate_eq]
  induction ps with
  | nil => simp
  | cons i ps ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [atom]
    omega

theorem summed {a d e : Booklet} (ha : a.Valid) (hd : d.Valid) (he : e.Valid)
    (hc : complete 7 ps = true) (c : Chart G s b 7) (hw : Normalized w) :
    0 ≤ ∑ t ∈ Finset.range b.size, c.P w t *
      (aggregate ps (atom a d e (b.get t)):ℝ) := by
  simp only [all_orders,Int.cast_add,mul_add,Finset.sum_add_distrib]
  exact add_nonneg
    (add_nonneg (ha.transfer (r:=1) (k:=3) hc c hw) (hd.transfer (r:=3) (k:=2) hc c hw))
    (he.transfer (r:=5) (k:=1) hc c hw)

end L128.Balance.Gram
#print axioms L128.Balance.Gram.summed
