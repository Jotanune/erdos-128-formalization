import Verify.Permutations

/-! Disjoint slots of an iid tuple. The two powers always belong to
the same physical law. No estimates from independence of a mixture. -/
namespace L128.Flags
open Erdos128
noncomputable section

variable {V I : Type*} [Fintype V] [Fintype I] {w : V → ℝ} {a b r k : Nat}

omit [Fintype V] in
theorem iid_append (w : V → ℝ) (x : Fin a → V) (y : Fin b → V) :
    iid w (a+b) (Fin.append x y) = iid w a x * iid w b y := by
  unfold iid
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem split_law (w : V → ℝ) (F : (Fin (a+b) → V) → ℝ) :
    lawMean (iid w (a+b)) F =
      lawMean (productLaw (iid w a) (iid w b)) (fun z => F (Fin.append z.1 z.2)) := by
  symm
  apply Fintype.sum_equiv (Fin.appendEquiv a b)
  rintro ⟨x,y⟩
  change iid w a x * iid w b y * F (Fin.append x y) =
      iid w (a+b) (Fin.append x y) * F (Fin.append x y)
  rw [iid_append]

theorem split_mean (w : V → ℝ) (F : (Fin (a+b) → V) → ℝ) :
    lawMean (iid w (a+b)) F =
      lawMean (iid w a) fun x => lawMean (iid w b) fun y => F (Fin.append x y) := by
  rw [split_law]
  exact fubini _ _ (fun x y => F (Fin.append x y))

def first (b : Nat) (x : Fin (a+b) → V) : Fin a → V := fun i => x (Fin.castAdd b i)
def last (a : Nat) (x : Fin (a+b) → V) : Fin b → V := fun i => x (Fin.natAdd a i)

omit [Fintype V] in
theorem first_append (x : Fin a → V) (y : Fin b → V) :
    first b (Fin.append x y) = x := funext (Fin.append_left x y)

omit [Fintype V] in
theorem last_append (x : Fin a → V) (y : Fin b → V) :
    last a (Fin.append x y) = y := funext (Fin.append_right x y)

theorem disjoint (w : V → ℝ) (F : (Fin a → V) → ℝ) (H : (Fin b → V) → ℝ) :
    lawMean (iid w (a+b)) (fun x => F (first b x) * H (last a x)) =
      lawMean (iid w a) F * lawMean (iid w b) H := by
  rw [split_law]
  simp only [first_append,last_append,independent]

theorem project (hw : Normalized w) (F : (Fin a → V) → ℝ) (b : Nat) :
    lawMean (iid w (a+b)) (fun x => F (first b x)) = lawMean (iid w a) F := by
  rw [split_mean]
  simp only [first_append,lawMean_const (normalized_iid hw _)]

def sameRoots (r k : Nat) (f : (Fin r → V) → I → (Fin k → V) → ℝ) (i j : I)
    (x : Fin (r+(k+k)) → V) :=
  f (first (k+k) x) i (first k (last r x)) * f (first (k+k) x) j (last k (last r x))

omit [Fintype I] in
theorem common_roots (w : V → ℝ) (f : (Fin r → V) → I → (Fin k → V) → ℝ) (i j : I) :
    lawMean (iid w (r+(k+k))) (sameRoots r k f i j) =
       joint (iid w r) (iid w k) f i j := by
  rw [split_mean]
  simp only [sameRoots,first_append,last_append,disjoint,joint_gram]

theorem shared_psd (hw : Normalized w) (f : (Fin r → V) → I → (Fin k → V) → ℝ)
    (c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * lawMean (iid w (r+(k+k))) (sameRoots r k f i j) := by
  simp only [common_roots]
  exact joint_psd _ (normalized_iid hw _).1 _ _ _

/-- All flags in a conditioned Gram may be scaled by the same arbitrary
nonnegative function of the roots, including a root-event indicator. -/
theorem weighted_psd (hw : Normalized w) (f : (Fin r → V) → I → (Fin k → V) → ℝ)
    (weight : (Fin r → V) → ℝ) (hn : ∀ x, 0 ≤ weight x) (c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      lawMean (iid w (r+(k+k))) (fun x => weight (first (k+k) x) * sameRoots r k f i j x) := by
  let p := fun x => iid w r x * weight x
  have he (i j : I) :
      lawMean (iid w (r+(k+k))) (fun x => weight (first (k+k) x) * sameRoots r k f i j x) =
        joint p (iid w k) f i j := by
    rw [split_mean,joint_gram]
    simp only [sameRoots,first_append,last_append]
    unfold lawMean p
    apply Finset.sum_congr rfl
    intro x _
    have ht := disjoint w (f x i) (f x j)
    unfold lawMean at ht
    dsimp only
    rw [← ht]
    simp only [Finset.mul_sum,mul_assoc,mul_left_comm]
  simp only [he]
  exact joint_psd _ (fun x => mul_nonneg ((normalized_iid hw _).1 x) (hn x)) _ _ _

end
end L128.Flags
#print axioms L128.Flags.disjoint
#print axioms L128.Flags.weighted_psd
