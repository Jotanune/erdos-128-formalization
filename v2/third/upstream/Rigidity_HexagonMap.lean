import Rigidity_HexagonLedger
import Rigidity_PatternFibres
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction
noncomputable section

structure Classes {I : Type} (E : I→I→Prop) (t : Fin 6→I) (φ : I→Fin 9) : Prop where
  trace : ∀ i x,i∈patterns (φ x) ↔ E (t i) x
  rooted : ∀ i,φ (t i)=representative i
  edge : ∀ x y,E x y → Disjoint (patterns (φ x)) (patterns (φ y))
  complete : ∀ x y,completePair (φ x) (φ y) → E x y

theorem classes_of_cycle {I : Type} {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (tf : TriangleFree E) (maxi : ∀ x y,x≠y → ¬E x y → ∃ z,E x z ∧ E y z)
    (t : Fin 6→I) (lab : ∀ i j,j∈near i ↔ E (t i) (t j))
    (two : ∀ x,(univ.filter (fun j=>E (t j) x)).card=2) : ∃ φ,Classes E t φ := by
  let S (x : I):=univ.filter (fun j=>E (t j) x)
  have legal x : S x∈(univ.powersetCard 2).filter (fun U=>∀ i∈U,Disjoint U (near i)) := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,two x⟩,?_⟩
    intro i hi;apply Finset.disjoint_left.mpr
    intro j hj nj;exact tf (t i) (t j) x ((lab i j).mp nj) (mem_filter.mp hj).2 (sy (mem_filter.mp hi).2)
  have place x : ∃ k,patterns k=S x := by
    obtain ⟨k,_,eq⟩:=mem_image.mp (catalogue (legal x));exact ⟨k,eq⟩
  choose φ shape using place
  have tr i x : i∈patterns (φ x) ↔ E (t i) x := by simp [shape,S]
  have sep {x y} (e : E x y) : Disjoint (patterns (φ x)) (patterns (φ y)) := by
    apply Finset.disjoint_left.mpr
    intro j hx hy;exact tf (t j) x y ((tr j x).mp hx) e (sy ((tr j y).mp hy))
  refine ⟨φ,tr,?_,fun _ _ h=>sep h,?_⟩
  · intro j;apply canonical.1;rw [canonical.2];ext i
    exact (tr i (t j)).trans ⟨fun h=>(lab j i).mpr (sy h),fun h=>sy ((lab j i).mp h)⟩
  · intro x y dis
    have ne : x≠y := by rintro rfl;exact distinct_patterns _ dis.1
    by_contra miss
    obtain ⟨z,xz,yz⟩:=maxi x y ne miss
    exact dis.2 _ ⟨sep xz,sep yz⟩

theorem hubs_real {I : Type} {E : I→I→Prop} {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ)
    (maxi : ∀ x y,x≠y → ¬E x y → ∃ z,E x z ∧ E y z)
    (lab : ∀ i j,j∈near i ↔ E (t i) (t j)) (k : Fin 3) : ∃ z,φ z=core k := by
  obtain ⟨l,r,ne,non,unique⟩:=hub_indices k
  have left : φ (t (origin k))=first k:=(m.rooted _).trans l
  have right : φ (t (far k))=last k:=(m.rooted _).trans r
  have diff : t (origin k)≠t (far k):=fun h=>ne (left.symm.trans ((congrArg φ h).trans right))
  obtain ⟨z,a,b⟩:=maxi _ _ diff (fun e=>non ((lab _ _).mpr e))
  exact ⟨z,unique _ (left ▸ m.edge _ _ a) (right ▸ m.edge _ _ b)⟩
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.classes_of_cycle
#print axioms SparseHalfSuite.Graphon.Hexagon.hubs_real

