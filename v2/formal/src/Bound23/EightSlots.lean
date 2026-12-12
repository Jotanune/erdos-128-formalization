import Bound23.Sampling
import Bound23.Joined
import Bound23.Core

namespace L128.Bound23
open Erdos128 Host Universal Flags Bank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {w : V → ℝ} {G : SimpleGraph V}
variable {f : Field} {q : Rule} {t : ℝ}

def extend {n : ℕ} (h : 0 < n) (x : Fin n → V) : ℕ → V :=
  fun i => x ⟨i%n,Nat.mod_lt _ h⟩

def sixValue (f : Field) (q : Rule) (G : SimpleGraph V) (t : ℝ) (x : Fin 8 → V) : ℝ :=
  let r := extend (n:=6) (by decide) (Flags.first 2 x)
  if f.matches G r then q.eval t (entries6 f G r (Flags.last 6 x)) else 0

def fourValue (f : Field) (q : Rule) (G : SimpleGraph V) (t : ℝ) (x : Fin 8 → V) : ℝ :=
  let r := extend (n:=4) (by decide) (Flags.first 4 x)
  if f.matches G r then q.eval t (entries4 f G r (Flags.last 4 x)) else 0

def sample8 (f : Field) (q : Rule) (G : SimpleGraph V) (t : ℝ) :=
  if f.roots = 6 then sixValue f q G t else fourValue f q G t

theorem Field.shape (hf : f.test = true) :
    (f.roots = 6 ∧ f.weighting = .one) ∨ f.roots = 4 := by
  simp only [Field.test,Bool.and_eq_true] at hf
  have ha := hf.2
  cases h : f.weighting <;> simp only [h,decide_eq_true_eq] at ha
  · exact Or.inl ⟨ha.1,rfl⟩
  · exact Or.inr ha.1
  · exact Or.inr ha.1

def rootMean (n : ℕ) (f : Field) (q : Rule) (G : SimpleGraph V) (w : V → ℝ) (t : ℝ) :=
  if h : 0 < n then lawMean (iid w n) fun a =>
      let r := extend h a
      if f.matches G r then q.eval t (f.cost G w r) else 0
  else 0

theorem sample8_mean (hf : f.test = true) (hc : Admissible q f)
    (G : SimpleGraph V) (hw : Normalized w) (t : ℝ) :
    lawMean (iid w 8) (sample8 f q G t) = f.rooted G w q t := by
  rcases Field.shape hf with ⟨hu,hh⟩|hu
  · rw [sample8,if_pos hu,Flags.split_mean (a:=6) (b:=2)]
    change _ = rootMean f.roots f q G w t
    rw [hu,rootMean,dif_pos (by decide : 0 < 6)]
    apply Finset.sum_congr rfl
    intro x _
    apply congrArg (fun y => iid w 6 x*y)
    let r := extend (n:=6) (by decide) x
    simp only [sixValue,first_append,last_append]
    change lawMean (iid w 2) (fun y => if f.matches G r then q.eval t (entries6 f G r y) else 0) =
      if f.matches G r then q.eval t (f.cost G w r) else 0
    by_cases h : f.matches G r
    · simp only [if_pos h,tail_six hh hc hw]
    · simp only [if_neg h,lawMean_const (normalized_iid hw _)]
  · rw [sample8,if_neg (by omega : f.roots ≠ 6),Flags.split_mean (a:=4) (b:=4)]
    change _ = rootMean f.roots f q G w t
    rw [hu,rootMean,dif_pos (by decide : 0 < 4)]
    apply Finset.sum_congr rfl
    intro x _
    apply congrArg (fun y => iid w 4 x*y)
    let r := extend (n:=4) (by decide) x
    simp only [fourValue,first_append,last_append]
    change lawMean (iid w 4) (fun y => if f.matches G r then q.eval t (entries4 f G r y) else 0) =
      if f.matches G r then q.eval t (f.cost G w r) else 0
    by_cases h : f.matches G r
    · simp only [if_pos h,tail_four hf hc hw]
    · simp only [if_neg h,lawMean_const (normalized_iid hw _)]

theorem act_attached (hq : q ∈ direct) : Admissible q (table q.f) :=
  admissible (List.all_eq_true.mp linkage _ hq)

theorem direct_eight (hq : q ∈ direct)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (ht : 0 ≤ t) (hu : t ≤ 1) (he : density G w = linear t (q.lo/10000) (q.hi/10000)) :
    0 ≤ lawMean (iid w 8) (sample8 (table q.f) q G t) := by
  rw [sample8_mean (table_ok q.f).1 (act_attached hq) G hw]
  exact direct_charge hq tf hw ce ht hu he

end
end L128.Bound23
#print axioms L128.Bound23.sample8_mean
#print axioms L128.Bound23.direct_eight
