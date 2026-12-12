import Projection.Sites

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


def Positive (A : ℕ→ℕ→ℝ) : Prop :=
  ∀ (I : Type u) [Fintype I] (p : I→ℝ) (φ : I→ℕ),
    0 ≤ lawMean p fun i=>lawMean p fun j=>A (φ i) (φ j)

def earn (r m : ℕ) (t : Finder) (G : SimpleGraph V) (A : ℕ→ℕ→ℝ)
    (x : Fin (r+(m+m))→V) : ℝ :=
  A (badge t G (first (m+m) x) (foot false x))
    (badge t G (first (m+m) x) (foot true x))

theorem earn_nonnegative [Fintype V] (r m : ℕ) (t : Finder) (G : SimpleGraph V)
    (hw : Normalized w) {A : ℕ→ℕ→ℝ} (h : Positive.{u} A) :
    0 ≤ lawMean (iid w (r+(m+m))) (earn r m t G A) := by
  rw [Flags.split_mean]
  unfold lawMean
  apply Finset.sum_nonneg
  intro x _
  refine mul_nonneg ((normalized_iid hw _).1 _) ?_
  change 0 ≤ lawMean (iid w (m+m)) (fun y=>earn r m t G A (Fin.append x y))
  rw [Flags.split_mean]
  simp only [earn,foot,first_append,last_append,Bool.false_eq_true,↓reduceIte]
  exact h _ _ (badge t G x)

variable {r m : ℕ}
theorem untouched (t : Finder) (G : SimpleGraph V) (A : ℕ→ℕ→ℝ)
    (x : Fin (r+(m+m))→V) (z : Three r m m) :
    earn r m t G A (fun i=>x (blocks z i)) = earn r m t G A x := by
  unfold earn
  rw [←badge_fixed t G (first (m+m) x) (foot false x) z.1 z.2.1,
      ←badge_fixed t G (first (m+m) x) (foot true x) z.1 z.2.2]
  unfold foot first last
  simp only [blocks,join_left,join_right,Bool.false_eq_true,↓reduceIte]

theorem grouped_earn (t : Finder) (G : SimpleGraph V) (A : ℕ→ℕ→ℝ)
    (x : Fin (r+(m+m))→V) :
    grouped r m m (earn r m t G A) x =
      (r.factorial*(m.factorial*m.factorial):ℝ)*earn r m t G A x := by
  simp only [grouped,untouched,Finset.sum_const,Finset.card_univ,Three,Sym,Fintype.card_prod,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]

def tie (r m : ℕ) (T : Book) (t : Palette) (p : ℕ→ℕ) (g : Marker) :=
  let v:=p g.left; let u:=p g.right
  (tone (r+m) T t (link v) (highlight r m g.permLeft v),
   tone (r+m) T t (link u) (highlight r m g.permRight u))

def frameTotal (xs : List Marker) (index : Marker→ℕ×ℕ) (A : ℕ→ℕ→ℝ) :=
  (xs.map fun g=>A (index g).1 (index g).2).sum

variable {xs : List Marker} {ds : List ℕ} {t : Palette} {T : Book}
variable {b : Family} {p : ℕ→ℕ→ℕ}

theorem earnings (h : Markers r m xs ds) (hp : Located (r+m) T b ds p 0 b.size)
    (ht : Colours (r+m) T t 0 T.size) (A : ℕ→ℕ→ℝ) {i : ℕ} (hi : i < b.size)
    (x : Fin (r+(m+m))→V) (hx : Fits G x (graph b i)) :
    (r.factorial*(m.factorial*m.factorial):ℝ)*
        frameTotal xs (tie r m T t (p i)) A=sym (earn r m t.labels G A) x := by
  unfold frameTotal
  rw [←List.sum_map_mul_left]
  apply grouped_marker h.1
  intro g hg σ hs
  obtain ⟨⟨hl,hr⟩,hp1,hp2⟩:=h.2 g hg
  rw [grouped_earn,earn,certified_view hp1 (hp i (Nat.zero_le _) hi _ hl) ht
       (strip_fits false x hx σ hs),
       certified_view hp2 (hp i (Nat.zero_le _) hi _ hr) ht
       (strip_fits true x hx σ hs)]
  rfl

theorem frame_positive [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
    (c : Complete.{u} (r+(m+m)) b) (h : Markers r m xs ds)
    (hp : Located (r+m) T b ds p 0 b.size)
    (ht : Colours (r+m) T t 0 T.size) {A : ℕ→ℕ→ℝ} (ha : Positive.{u} A) :
    0 ≤ expect tf w c (fun i=>frameTotal xs (tie r m T t (p i)) A) := by
  have he:=sym_expect tf c w _ (earn r m t.labels G A) (fun _ hi=>earnings h hp ht A hi)
  rw [expect_mul] at he
  have hn := earn_nonnegative r m t.labels G hw ha
  have hpos : 0 ≤ ((r+(m+m)).factorial:ℝ) := by positivity
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<r.factorial*(m.factorial*m.factorial) by positivity)
  rw [he]
  exact mul_nonneg hpos hn

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.earn_nonnegative
#print axioms L128.Bound23.Price.Projection.untouched
#print axioms L128.Bound23.Price.Projection.grouped_earn
#print axioms L128.Bound23.Price.Projection.earnings
#print axioms L128.Bound23.Price.Projection.frame_positive
