import Main_RepairedShoreComplete
open Finset
namespace SparseHalfSuite.RepairedPhysical
noncomputable section

def oriented (c : ℝ) (b : Bool) : Bool := if c<0 then !b else b

theorem shore_rescale (x : Site→ℝ) {c : ℝ} (hc : c≠0) (t : ℝ) :
    shoreSet (fun i=>c*x i) t=shoreSet x (t/|c|) := by
  ext i
  simp only [shoreSet,mem_filter,mem_univ,true_and,abs_mul,div_le_iff₀ (abs_pos.mpr hc)]
  rw [mul_comm]

theorem signed_rescale (x : Site→ℝ) (S : Finset Site) {c : ℝ} (hc : c≠0) (b : Bool) :
    signedSet (fun i=>c*x i) S b=signedSet x S (oriented c b) := by
  ext i
  rcases lt_or_gt_of_ne hc with neg|pos
  · cases b <;> simp [signedSet,oriented,neg,mul_neg_iff,mul_pos_iff,not_lt_of_ge neg.le]
  · cases b <;> simp [signedSet,oriented,not_lt_of_ge pos.le,mul_neg_iff,mul_pos_iff,pos]

theorem oriented_involution (c : ℝ) (b : Bool) : oriented c (oriented c b)=b := by
  by_cases h : c<0 <;> simp [oriented,h]

def possibleRepaired (x : Site→ℝ) : Set ℝ := {q | ∃ t b m,
  admissible (shoreSet x t) (signedSet x (shoreSet x t) b) ∧ q=repairedBill (shoreSet x t) (signedSet x (shoreSet x t) b) m}
def possibleOld (x : Site→ℝ) : Set ℝ := {q | ∃ t b,
  admissible (shoreSet x t) (signedSet x (shoreSet x t) b) ∧ q=oldBill (shoreSet x t) (signedSet x (shoreSet x t) b)}

theorem rescale_sets (x : Site→ℝ) {c : ℝ} (hc : c≠0) :
    possibleRepaired (fun i=>c*x i)=possibleRepaired x ∧ possibleOld (fun i=>c*x i)=possibleOld x := by
  have back (t : ℝ) : t*|c| / |c|=t := by field_simp [abs_ne_zero.mpr hc]
  constructor
  · ext q;constructor
    · rintro ⟨t,b,m,ok,eq⟩
      simp only [shore_rescale x hc,signed_rescale x _ hc] at ok eq
      exact ⟨_,_,m,ok,eq⟩
    · rintro ⟨t,b,m,ok,eq⟩
      refine ⟨t*|c|,oriented c b,m,?_,?_⟩
      · simpa only [shore_rescale x hc,signed_rescale x _ hc,back,oriented_involution] using ok
      · simpa only [shore_rescale x hc,signed_rescale x _ hc,back,oriented_involution] using eq
  · ext q;constructor
    · rintro ⟨t,b,ok,eq⟩
      simp only [shore_rescale x hc,signed_rescale x _ hc] at ok eq
      exact ⟨_,_,ok,eq⟩
    · rintro ⟨t,b,ok,eq⟩
      refine ⟨t*|c|,oriented c b,?_,?_⟩
      · simpa only [shore_rescale x hc,signed_rescale x _ hc,back,oriented_involution] using ok
      · simpa only [shore_rescale x hc,signed_rescale x _ hc,back,oriented_involution] using eq

theorem modal_shore_minima {x : Site→ℝ} (box : Boxed x) (twins : x 16=x 17) {c : ℝ} (hc : c≠0) :
    IsLeast (possibleRepaired (fun i=>c*x i)) (4306971/164738000) ∧
    IsLeast (possibleOld (fun i=>c*x i)) (4484721/164738000) := by
  rw [(rescale_sets x hc).1,(rescale_sets x hc).2]
  exact shore_minima box twins

theorem positive_threshold_minima {x : Site→ℝ} (box : Boxed x) (twins : x 16=x 17) :
    IsLeast {q : ℝ | ∃ (t : ℝ) (b : Bool) (m : ℝ),0<t ∧
      admissible (shoreSet x t) (signedSet x (shoreSet x t) b) ∧ q=repairedBill (shoreSet x t) (signedSet x (shoreSet x t) b) m} (4306971/164738000) ∧
    IsLeast {q : ℝ | ∃ (t : ℝ) (b : Bool),0<t ∧
      admissible (shoreSet x t) (signedSet x (shoreSet x t) b) ∧ q=oldBill (shoreSet x t) (signedSet x (shoreSet x t) b)} (4484721/164738000) := by
  obtain ⟨_,_,ok,_,o,_,p⟩:=at_winning_level box twins
  have pos : 0 < |x 5| := (abs_nonneg (x 15)).trans_lt (rank_decreases box (show siteRank 5<siteRank 15 by decide +kernel))
  obtain ⟨rep,old⟩:=shore_minima box twins
  constructor
  · refine ⟨⟨|x 5|,false,78/287,pos,ok,p.symm⟩,?_⟩
    rintro q ⟨t,b,m,_,ad,eq⟩;exact rep.2 ⟨t,b,m,ad,eq⟩
  · refine ⟨⟨|x 5|,false,pos,ok,o.symm⟩,?_⟩
    rintro q ⟨t,b,_,ad,eq⟩;exact old.2 ⟨t,b,ad,eq⟩

end
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.positive_threshold_minima
#print axioms SparseHalfSuite.RepairedPhysical.shore_rescale
#print axioms SparseHalfSuite.RepairedPhysical.signed_rescale
#print axioms SparseHalfSuite.RepairedPhysical.oriented_involution
#print axioms SparseHalfSuite.RepairedPhysical.rescale_sets
#print axioms SparseHalfSuite.RepairedPhysical.modal_shore_minima
