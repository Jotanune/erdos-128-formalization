import Inertia_ContactTest
open Finset R3Spectral
namespace SparseHalfSuite.Schur
open Contacts
noncomputable section

def extraOrder : Extension→ℕ
  | .pendant=>4 | .twoStep=>2 | .missing=>2

theorem extra_bound (e : Extension) (c : List ℕ) (sub : c.Sublist (newMasks e.base))
    (ok : c.Pairwise fun i j=>(i,j)∈pairs e.base (newMasks e.base)) : c.length≤extraOrder e := by
  cases e with
  | pendant=>exact Pendant.new_type_bound sub ok
  | twoStep=>exact TwoStep.new_type_bound sub ok
  | missing=>exact Missing.new_type_bound sub ok

theorem base_plus_extra (e : Extension) : e.base.rows.length+extraOrder e≤10 := by cases e <;> decide

theorem contact_order {J : Type} [Fintype J] [DecidableEq J] (e : Extension) (A : M J)
    (tf : R4Sphere.TF A) (φ : e.vertices→J) (base : ∀ i j,A (φ i) (φ j)=baseReal e i j)
    (index : IndexAtMost 3 (fun x=>form A x x)) :
    let S := univ.image (mask e A φ)
    (S.erase 0).card≤e.base.rows.length+extraOrder e ∧ S.card≤11 := by
  classical
  let m := mask e A φ
  let S := univ.image m
  let allMasks := newMasks e.base
  let c := allMasks.filter (fun t=>decide (t∈S))
  have sub : c.Sublist allMasks := List.filter_sublist
  have increasing : c.Pairwise (·<·) := List.Pairwise.filter _
    (List.Pairwise.filter _ List.pairwise_lt_range)
  obtain ⟨classify,compatibleAll⟩ := contact_test e A tf φ base index
  have lift {s} (mem : s∈c) : ∃ v,m v=s := by
    have inS := of_decide_eq_true (List.mem_filter.mp mem).2
    exact (mem_image.mp inS).imp (fun v h=>h.2)
  have size := extra_bound e c sub (increasing.imp_of_mem (by
    intro s t sc tc lt
    obtain ⟨i,hi⟩ := lift sc
    obtain ⟨j,hj⟩ := lift tc
    have comp : compatible e.base s t=true := hi ▸ hj ▸ compatibleAll i j
    apply List.mem_flatMap.mpr
    refine ⟨s,sub.subset sc,List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨sub.subset tc,?_⟩,rfl⟩⟩
    simp [lt,comp]))
  have cover : S.erase 0⊆e.base.rows.toFinset ∪ c.toFinset := by
    intro v h
    obtain ⟨nonzero,inS⟩ := mem_erase.mp h
    by_cases old : v∈e.base.rows
    · exact mem_union_left _ (List.mem_toFinset.mpr old)
    · apply mem_union_right;apply List.mem_toFinset.mpr
      obtain ⟨i,_,hi⟩ := mem_image.mp inS
      subst v
      exact List.mem_filter.mpr ⟨classify i nonzero old,decide_eq_true inS⟩
  have count := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (List.toFinset_card_le _) ((List.toFinset_card_le _).trans size)))
  have all : S⊆insert 0 (S.erase 0) := by intro i hi;by_cases z : i=0 <;> simp [z,hi]
  have bound := (card_le_card all).trans (card_insert_le _ _)
  have cap := base_plus_extra e
  exact ⟨count,by change S.card≤11;omega⟩

end
end SparseHalfSuite.Schur
#print axioms SparseHalfSuite.Schur.extra_bound
#print axioms SparseHalfSuite.Schur.base_plus_extra
#print axioms SparseHalfSuite.Schur.contact_order
