import GramFamilyData

namespace HybridFiniteLift.Grams
open scoped BigOperators

theorem all_fit : active.toList.all
    (fun q => decide (q.roots+(q.tail+q.tail)=8)) = true :=
  List.all_eq_true.mpr (fun q _ => decide_eq_true q.fits)

noncomputable def contribution {V : Type*} [Fintype V] (w : V → ℝ)
    (G : TFGraph V) (q : Recipe) : ℝ :=
  if h : q.roots+(q.tail+q.tail)=8 then
    (q.weightNum:ℝ)/(q.weightDen:ℝ) *
    expectation Positions w (fun x => orbit8 (host q h) (induced G x))
  else 0

theorem every_actual_gram {V : Type*} [Fintype V] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (G : TFGraph V) (q : Recipe) (hq : q ∈ active.toList) :
    ∃ h : q.roots+(q.tail+q.tail)=8, 0 ≤ (q.weightNum:ℝ)/(q.weightDen:ℝ) *
       expectation Positions w (fun x => orbit8 (host q h) (induced G x)) := by
  have fit : q.roots+(q.tail+q.tail)=8 :=
    of_decide_eq_true (List.all_eq_true.mp all_fit q hq)
  exact ⟨fit,weighted_gram w hw G q fit⟩

theorem sum_all_360_nonnegative {V : Type*} [Fintype V] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (G : TFGraph V) : 0 ≤ (active.toList.map (contribution w G)).sum := by
  have aux (l : List Recipe) : 0 ≤ (l.map (contribution w G)).sum := by
    induction l with
    | nil => simp
    | cons h t ih =>
      apply add_nonneg _ ih
      unfold contribution
      split
      · exact weighted_gram w hw G h _
      · exact le_rfl
  exact aux _

end HybridFiniteLift.Grams
#print axioms HybridFiniteLift.Grams.all_fit
#print axioms HybridFiniteLift.Grams.every_actual_gram
#print axioms HybridFiniteLift.Grams.sum_all_360_nonnegative

