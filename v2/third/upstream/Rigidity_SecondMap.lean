import Rigidity_SecondIndex
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction
noncomputable section

structure PatternMap {I : Type} (E : I→I→Prop) (t : Fin 12→I) (φ : I→Fin 25) : Prop where
  trace : ∀ i x,i∈pattern (φ x) ↔ E (t i) x
  rooted : ∀ i,φ (t i)=canonical i
  edge : ∀ x y,E x y → Disjoint (pattern (φ x)) (pattern (φ y))
  complete : ∀ x y,forced (φ x) (φ y) → E x y

theorem make_map {I : Type} {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (tf : TriangleFree E) (maxi : ∀ x y,x≠y → ¬E x y → ∃ z,E x z ∧ E y z)
    (t : Fin 12→I) (lab : ∀ i j,j∈near i ↔ E (t i) (t j))
    (four : ∀ x,(univ.filter (fun j=>E (t j) x)).card=4) : ∃ φ,PatternMap E t φ := by
  let S (x : I):=univ.filter (fun j=>E (t j) x)
  have legal x : S x∈patternCandidates near := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,four x⟩,?_⟩
    intro i hi;apply Finset.disjoint_left.mpr
    intro j hj nj;exact tf (t i) (t j) x ((lab i j).mp nj) (mem_filter.mp hj).2 (sy (mem_filter.mp hi).2)
  have existsLabel x : ∃ k,pattern k=S x := by
    obtain ⟨k,_,eq⟩:=mem_image.mp (catalogue (legal x));exact ⟨k,eq⟩
  choose φ shape using existsLabel
  have trace i x : i∈pattern (φ x) ↔ E (t i) x := by simp [shape,S]
  have sep {x y} (e : E x y) : Disjoint (pattern (φ x)) (pattern (φ y)) := by
    apply Finset.disjoint_left.mpr
    intro j hx hy;exact tf (t j) x y ((trace j x).mp hx) e (sy ((trace j y).mp hy))
  refine ⟨φ,trace,?_,fun _ _ h=>sep h,?_⟩
  · intro j;apply labels.1;rw [labels.2];ext i
    exact (trace i (t j)).trans ⟨fun h=>(lab j i).mpr (sy h),fun h=>sy ((lab j i).mp h)⟩
  · intro x y h
    have ne : x≠y := by rintro rfl;exact distinct_sites _ h.1
    by_contra miss
    obtain ⟨z,hx,hy⟩:=maxi x y ne miss
    exact h.2 (φ z) ⟨sep hx,sep hy⟩

theorem hub_occurs {I : Type} {E : I→I→Prop} {t : Fin 12→I} {φ : I→Fin 25}
    (m : PatternMap E t φ) (maxi : ∀ x y,x≠y → ¬E x y → ∃ z,E x z ∧ E y z)
    (lab : ∀ i j,j∈near i ↔ E (t i) (t j)) : ∃ z,φ z=20 := by
  have x : φ (t 3)=5 := (m.rooted 3).trans special.1
  have y : φ (t 7)=15 := (m.rooted 7).trans special.2.1
  have diff : t 3≠t 7 := by intro eq;rw [eq,y] at x;contradiction
  obtain ⟨z,a,b⟩:=maxi _ _ diff (fun e=>special.2.2 ((lab 3 7).mpr e))
  exact ⟨z,hub_unique _ (x ▸ m.edge _ _ a) (y ▸ m.edge _ _ b)⟩
end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.make_map
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.hub_occurs

