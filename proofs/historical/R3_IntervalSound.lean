import R3_Extremum
namespace R3Range
abbrev Box := ℚ × ℚ
def In (p : Box) (x : ℝ) : Prop := (p.1:ℝ)≤x ∧ x≤(p.2:ℝ)
def add (p q : Box) : Box := (p.1+q.1,p.2+q.2)
def prod (p q : Box) : Box :=
  (min (min (p.1*q.1) (p.1*q.2)) (min (p.2*q.1) (p.2*q.2)),
   max (max (p.1*q.1) (p.1*q.2)) (max (p.2*q.1) (p.2*q.2)))
def absB (p : Box) : Box := (max 0 (max p.1 (-p.2)),max (-p.1) p.2)
def clip {α : Type*} [LinearOrder α] [One α] [Neg α] (x : α) := max (-1) (min 1 x)
def clipB (p : Box) : Box := (clip p.1,clip p.2)

theorem add_sound {p q : Box} {x y : ℝ} (a : In p x) (b : In q y) : In (add p q) (x+y) := by
  simpa [In,add] using And.intro (add_le_add a.1 b.1) (add_le_add a.2 b.2)

private theorem affine {a b x : ℝ} (l : a≤x) (h : x≤b) (v : ℝ) :
    min (a*v) (b*v)≤x*v ∧ x*v≤max (a*v) (b*v) := by
  rcases le_total 0 v with pos|neg
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right l pos),
           le_trans (mul_le_mul_of_nonneg_right h pos) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right h neg),
           le_trans (mul_le_mul_of_nonpos_right l neg) (le_max_left _ _)⟩

theorem prod_sound {p q : Box} {x y : ℝ} (a : In p x) (b : In q y) : In (prod p q) (x*y) := by
  have main := affine a.1 a.2 y
  have h₀ := affine b.1 b.2 (p.1:ℝ)
  have h₁ := affine b.1 b.2 (p.2:ℝ)
  rw [mul_comm y,mul_comm (q.1:ℝ),mul_comm (q.2:ℝ)] at h₀ h₁
  unfold In prod
  push_cast
  exact ⟨le_trans (min_le_min h₀.1 h₁.1) main.1,le_trans main.2 (max_le_max h₀.2 h₁.2)⟩

theorem abs_sound {p : Box} {x : ℝ} (a : In p x) : In (absB p) |x| := by
  unfold In absB
  push_cast
  exact ⟨max_le (abs_nonneg _) (max_le (a.1.trans (le_abs_self _)) ((neg_le_neg a.2).trans (neg_le_abs _))),
    abs_le.mpr ⟨by linarith [le_max_left (-(p.1:ℝ)) (p.2:ℝ),a.1],
    a.2.trans (le_max_right _ _)⟩⟩

theorem clip_sound {p : Box} {x : ℝ} (a : In p x) : In (clipB p) (clip x) := by
  unfold In clipB clip
  push_cast
  exact ⟨max_le_max_left _ (min_le_min_left _ a.1),max_le_max_left _ (min_le_min_left _ a.2)⟩

inductive E where
  | lit (q : ℚ)
  | var (j : Fin 4)
  | add (a b : E)
  | mul (a b : E)
  | ab (a : E)
instance : Add E := ⟨E.add⟩
instance : Mul E := ⟨E.mul⟩
def bounds (g : Fin 4 → Box) : E → Box
  | .lit q => (q,q)
  | .var j => g j
  | .add a b => add (bounds g a) (bounds g b)
  | .mul a b => prod (bounds g a) (bounds g b)
  | .ab a => absB (bounds g a)
noncomputable def val (f : Fin 4 → ℝ) : E → ℝ
  | .lit q => q
  | .var j => f j
  | .add a b => val f a+val f b
  | .mul a b => val f a*val f b
  | .ab a => |val f a|
theorem sound (e : E) {g : Fin 4 → Box} {f : Fin 4 → ℝ} (h : ∀j, In (g j) (f j)) :
    In (bounds g e) (val f e) := by
  induction e with
  | lit q => exact ⟨le_rfl,le_rfl⟩
  | var j => exact h j
  | add a b ha hb => exact add_sound ha hb
  | mul a b ha hb => exact prod_sound ha hb
  | ab a ha => exact abs_sound ha
end R3Range
