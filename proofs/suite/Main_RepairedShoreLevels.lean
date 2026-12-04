import Main_RepairedModeData
open Finset SpectralReplay
namespace SparseHalfSuite.RepairedPhysical
open SparseHalfSuite.ReplayBounds
noncomputable section
abbrev Site := Fin 18

/-- Rank zero consists of two equal coordinates. The remaining ranks are singletons. -/
def siteRank : Site → Fin 17 := ![10,4,12,6,3,2,1,8,11,14,5,15,13,9,7,16,0,0]
def sitePositive (i : Site) : Bool := decide (0<(get boxes i.val).lo)
def loMagnitude (i : Site) : ℤ := max (get boxes i.val).lo (-(get boxes i.val).hi)
def hiMagnitude (i : Site) : ℤ := max (get boxes i.val).hi (-(get boxes i.val).lo)
def level (k : Fin 17) : Finset Site := univ.filter (fun i=>siteRank i≤k)
def coloredLevel (k : Fin 17) (positive : Bool) : Finset Site :=
  (level k).filter (fun i=>sitePositive i=positive)
def shoreSet (x : Site→ℝ) (t : ℝ) : Finset Site := univ.filter (fun i=>t≤|x i|)
def signedSet (x : Site→ℝ) (S : Finset Site) (positive : Bool) : Finset Site :=
  S.filter (fun i=>if positive then 0<x i else x i<0)
def Boxed (x : Site→ℝ) := ∀ i,Encloses (get boxes i.val) (x i)

theorem rank_table :
    (∀ i : Site, 0<(get boxes i).lo ∨ (get boxes i).hi<0) ∧
    (∀ i j : Site,siteRank i<siteRank j→hiMagnitude j<loMagnitude i) ∧
    (∀ i j : Site,siteRank i=siteRank j→ i=j ∨ (i=16∧j=17) ∨ (i=17∧j=16)) ∧
    (∀ k : Fin 17,∃ i : Site,siteRank i=k) := by decide +kernel

theorem magnitude_bounds {x : Site→ℝ} (box : Boxed x) (i : Site) :
    (loMagnitude i:ℝ)≤|x i| * scale ∧ |x i| * scale≤(hiMagnitude i:ℝ) := by
  obtain ⟨low,high⟩:=box i
  rw [←abs_of_pos scale_pos,←abs_mul]
  simp only [loMagnitude,hiMagnitude,Int.cast_max,Int.cast_neg,max_le_iff]
  exact ⟨⟨low.trans (le_abs_self _),(neg_le_neg high).trans (neg_le_abs _)⟩,
    abs_le.mpr ⟨by linarith only [low,le_max_right ((get boxes i.val).hi:ℝ) (-(get boxes i.val).lo:ℝ)],
                 high.trans (le_max_left _ _)⟩⟩

theorem rank_decreases {x : Site→ℝ} (box : Boxed x) {i j : Site} (h : siteRank i<siteRank j) :
    |x j| < |x i| := by
  have cmp:(hiMagnitude j:ℝ)<(loMagnitude i:ℝ):=by exact_mod_cast rank_table.2.1 i j h
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (magnitude_bounds box j).2 (lt_of_lt_of_le cmp (magnitude_bounds box i).1)) scale_pos.le

theorem rank_weak {x : Site→ℝ} (box : Boxed x) (twins : x 16=x 17) {i j : Site}
    (h : siteRank i≤siteRank j) : |x j| ≤ |x i| := by
  rcases h.lt_or_eq with strict|eq
  · exact (rank_decreases box strict).le
  · rcases rank_table.2.2.1 i j eq with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [twins]

theorem level_at {x : Site→ℝ} (box : Boxed x) (twins : x 16=x 17) (i : Site) :
    shoreSet x |x i|=level (siteRank i) := by
  ext j;simp only [shoreSet,level,mem_filter,mem_univ,true_and]
  constructor
  · intro jh;exact le_of_not_gt (fun bad=>(rank_decreases box bad).not_ge jh)
  · exact fun h=>rank_weak box twins h

theorem every_level {x : Site→ℝ} (box : Boxed x) (twins : x 16=x 17) (t : ℝ)
    (openSet : (shoreSet x t).Nonempty) : ∃ k : Fin 17,shoreSet x t=level k := by
  obtain ⟨i,hi,maximal⟩:=exists_max_image (shoreSet x t) siteRank openSet
  refine ⟨siteRank i,?_⟩
  ext j
  simp only [level,mem_filter,mem_univ,true_and]
  constructor
  · exact fun hj=>maximal j hj
  · intro hj;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans (rank_weak box twins hj)⟩

theorem sign_matches {x : Site→ℝ} (box : Boxed x) (k : Fin 17) (b : Bool) :
    signedSet x (level k) b=coloredLevel k b := by
  ext i
  have fact : (0<x i ↔ sitePositive i=true) ∧ (x i<0 ↔ sitePositive i=false) := by
    obtain ⟨low,high⟩:=box i
    rcases rank_table.1 i with pos|neg
    · have h:(0:ℝ)<(get boxes i.val).lo:=by exact_mod_cast pos
      have xpos:=pos_of_mul_pos_left (h.trans_le low) scale_pos.le
      simp [sitePositive,pos,xpos,not_lt_of_ge xpos.le]
    · have h:((get boxes i.val).hi:ℝ)<0:=by exact_mod_cast neg
      have xn : x i<0 := by
        by_contra! hx;exact (high.trans_lt h).not_ge (mul_nonneg hx scale_pos.le)
      have nlo : ¬0<(get boxes i.val).lo := by
        intro q;have l:(0:ℝ)<(get boxes i.val).lo:=by exact_mod_cast q
        exact (l.trans_le (low.trans high)).not_ge h.le
      simp [sitePositive,nlo,xn,not_lt_of_ge xn.le]
  cases b <;> simp [signedSet,coloredLevel,fact]

end
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.rank_table
#print axioms SparseHalfSuite.RepairedPhysical.magnitude_bounds
#print axioms SparseHalfSuite.RepairedPhysical.rank_decreases
#print axioms SparseHalfSuite.RepairedPhysical.rank_weak
#print axioms SparseHalfSuite.RepairedPhysical.level_at
#print axioms SparseHalfSuite.RepairedPhysical.every_level
#print axioms SparseHalfSuite.RepairedPhysical.sign_matches
