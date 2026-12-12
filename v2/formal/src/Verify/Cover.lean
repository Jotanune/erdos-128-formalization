import Verify.Bernstein

/-! A coverage checker for ordered, possibly overlapping intervals in ℚ,
with a real membership conclusion retaining each exact label. -/
namespace L128.Cover
structure Band where
  key : String
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

def check (lo hi : ℚ) : List Band → Bool
  | [] => false
  | s::ss => decide (s.lo ≤ lo ∧ lo ≤ s.hi) &&
      (decide (hi ≤ s.hi) || check s.hi hi ss)

def Holds (s : Band) (x : ℝ) : Prop := s.lo ≤ x ∧ x ≤ s.hi

theorem sound {lo hi : ℚ} {ss : List Band} (h : check lo hi ss = true)
    {x : ℝ} (hl : lo ≤ x) (hu : x ≤ hi) : ∃ s ∈ ss, Holds s x := by
  induction ss generalizing lo with
  | nil => simp [check] at h
  | cons s ss ih =>
    simp only [check,Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have hs : (s.lo : ℝ) ≤ lo := by exact_mod_cast h.1.1
    rcases le_or_gt x (s.hi : ℝ) with hx|hx
    · exact ⟨s,List.mem_cons_self,hs.trans hl,hx⟩
    · have hnot : ¬ hi ≤ s.hi := by
        intro he
        have hh : (hi : ℝ) ≤ s.hi := by exact_mod_cast he
        exact hx.not_ge (hu.trans hh)
      obtain ⟨t,ht,hm⟩ := ih (h.2.resolve_left hnot) hx.le
      exact ⟨t,List.mem_cons_of_mem _ ht,hm⟩

/-- A tree may split an arbitrary real-valued projection. The continuation
receives the original object with all ancestor constraints still true. -/
inductive Partition (α K : Type*) where
  | leaf (key : K)
  | split (probe : α → ℝ) (cut : ℚ) (left right : Partition α K)

namespace Partition
variable {α K : Type*}

def valid (P : K → α → Prop) (D : α → Prop) : Partition α K → Prop
  | .leaf k => ∀ x, D x → P k x
  | .split f b l r => valid P (fun x => D x ∧ f x ≤ b) l ∧
                        valid P (fun x => D x ∧ b ≤ f x) r

def labels : Partition α K → List K
  | .leaf k => [k]
  | .split _ _ l r => labels l ++ labels r

theorem sound {P : K → α → Prop} {D : α → Prop} {t : Partition α K}
    (h : valid P D t) {x : α} (hx : D x) : ∃ k ∈ labels t, P k x := by
  induction t generalizing D with
  | leaf k => exact ⟨k,List.mem_singleton_self _,h x hx⟩
  | split f b l r il ir =>
    rw [valid] at h
    rcases le_total (f x) (b : ℝ) with he|he
    · obtain ⟨k,hk,hp⟩ := il h.1 ⟨hx,he⟩
      exact ⟨k,List.mem_append_left _ hk,hp⟩
    · obtain ⟨k,hk,hp⟩ := ir h.2 ⟨hx,he⟩
      exact ⟨k,List.mem_append_right _ hk,hp⟩
end Partition
end L128.Cover
