import ThirdSignatures

open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Palette
open Minimum PathStructure DegreeReduction
noncomputable section

def label (a b c d : ℕ) := 2^a ||| 2^b ||| 2^c ||| (2^d : ℕ)
def coded (S : Pattern12) (n : ℕ) : Prop :=
  ∀ i : ℕ,n.testBit i=true ↔ ∃ j∈S,j.val=i

theorem label_four (S : Pattern12) (h : S.card=4) :
    let f := S.orderEmbOfFin h
    coded S (label (f 0) (f 1) (f 2) (f 3)) := by
  intro f i
  simp only [label,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  have hits (j : Fin 4) (e : (f j).val = i) : ∃ k∈S,k.val=i :=
    ⟨f j,S.orderEmbOfFin_mem h j,e⟩
  constructor
  · rintro (((a|b)|c)|d)
    · exact hits 0 a
    · exact hits 1 b
    · exact hits 2 c
    · exact hits 3 d
  · rintro ⟨k,hk,rfl⟩
    have mem : k ∈ Set.range f := (S.range_orderEmbOfFin h).symm ▸ (show k ∈ (S : Set (Fin 12)) from hk)
    obtain ⟨j,rfl⟩:=mem
    fin_cases j <;> simp [f]

theorem bit_overlap {S T : Pattern12} {s t : ℕ} (a : coded S s) (b : coded T t)
    (test : s &&& t ≠ 0) : ¬Disjoint S T := by
  intro dis
  apply test
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases h : s.testBit i = true
  · rw [h,Bool.true_and]
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨x,hx,ex⟩:=(a i).mp h
    obtain ⟨y,hy,ey⟩:=(b i).mp ht
    have eq : x=y := Fin.ext (ex.trans ey.symm)
    exact Finset.disjoint_left.mp dis hx (eq ▸ hy)
  · simp [h]

def edge (H i j : ℕ) := H.testBit (12*i+j)
def validRow (H : ℕ) (N : Fin 12 → Pattern12) : Prop :=
  ∀ i j : Fin 12, edge H i j = true ↔ j∈N i
instance (H N) : Decidable (validRow H N) := by unfold validRow; infer_instance

def colourTest (F : Fin 3 → List ℕ) (a b c d : ℕ) : Bool :=
  let v := label a b c d
  (F 0).contains v || (F 1).contains v || (F 2).contains v
def check (H : ℕ) (F : Fin 3 → List ℕ) : Bool :=
  (List.range 12).all fun d =>
    (List.range d).all fun c => edge H c d ||
      (List.range c).all fun b => edge H b c || edge H b d ||
        (List.range b).all fun a => edge H a b || edge H a c || edge H a d || colourTest F a b c d
def proper (A : List ℕ) := A.all fun a => A.all fun b => (a &&& b) != 0

def Verified (H : ℕ) (F : Fin 3 → List ℕ) (N : Fin 12 → Pattern12) : Prop :=
  validRow H N ∧ check H F=true ∧ ∀ i,proper (F i)=true
instance (H F N) : Decidable (Verified H F N) := by unfold Verified;infer_instance

theorem assigned {H : ℕ} {F : Fin 3 → List ℕ} {N : Fin 12 → Pattern12} (ok : Verified H F N)
    (S : Pattern12) (good : S∈patternCandidates N) :
    ∃ k,∃ v∈F k,coded S v := by
  have cap := mem_filter.mp good
  have size := (mem_powersetCard.mp cap.1).2
  let f := S.orderEmbOfFin size
  have no (i j : Fin 4) : edge H (f i) (f j) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    exact Finset.disjoint_left.mp (cap.2 (f i) (S.orderEmbOfFin_mem size i))
      (S.orderEmbOfFin_mem size j) ((ok.1 _ _).mp hit)
  have up (i j : Fin 4) (ij : i<j) : (f i).val ∈ List.range (f j).val :=
    List.mem_range.mpr (f.strictMono ij)
  have one := List.all_eq_true.mp ok.2.1 (f 3).val (List.mem_range.mpr (f 3).isLt)
  have two := List.all_eq_true.mp one (f 2).val (up 2 3 (by decide))
  rw [no,Bool.false_or] at two
  have three := List.all_eq_true.mp two (f 1).val (up 1 2 (by decide))
  rw [no,no,Bool.false_or,Bool.false_or] at three
  have four := List.all_eq_true.mp three (f 0).val (up 0 1 (by decide))
  simp only [no,Bool.false_or,colourTest,Bool.or_eq_true,List.contains_iff_mem] at four
  rcases four with (h|h)|h
  · exact ⟨0,_,h,label_four S size⟩
  · exact ⟨1,_,h,label_four S size⟩
  · exact ⟨2,_,h,label_four S size⟩

theorem colourable {I : Type} {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (tf : TriangleFree E) (t : Fin 12 → I)
    {H : ℕ} {F : Fin 3 → List ℕ} {N : Fin 12 → Pattern12} (ok : Verified H F N)
    (lab : ∀ i j,j∈N i ↔ E (t i) (t j))
    (four : ∀ x,(univ.filter (fun j=>E (t j) x)).card=4) : ThreeColours E := by
  let S (x : I):=univ.filter (fun j=>E (t j) x)
  have legal x : S x∈patternCandidates N := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,four x⟩,?_⟩
    intro i hi
    apply Finset.disjoint_left.mpr
    intro j hj nj
    exact tf (t i) (t j) x ((lab i j).mp nj) (mem_filter.mp hj).2 (sy (mem_filter.mp hi).2)
  choose c v inside tag using fun x => assigned ok (S x) (legal x)
  refine ⟨c,?_⟩
  intro x y he xy
  have py : v y∈F (c x) := he ▸ inside y
  have test := List.all_eq_true.mp (List.all_eq_true.mp (ok.2.2 (c x)) _ (inside x)) _ py
  apply bit_overlap (tag x) (tag y) (by simpa using test)
  apply Finset.disjoint_left.mpr
  intro i a b
  exact tf (t i) x y (mem_filter.mp a).2 xy (sy (mem_filter.mp b).2)
end
end SparseHalfSuite.Graphon.Third.Palette
#print axioms SparseHalfSuite.Graphon.Third.Palette.label_four
#print axioms SparseHalfSuite.Graphon.Third.Palette.bit_overlap
#print axioms SparseHalfSuite.Graphon.Third.Palette.assigned
#print axioms SparseHalfSuite.Graphon.Third.Palette.colourable
