import Rigidity_PatternFibres
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I K : Type} [DecidableEq I] [DecidableEq K]

def liftFibre {φ : I→K} {k : K} (U : Finset (Fibre φ k)) : Finset I:=U.map (Function.Embedding.subtype _)
def twoFibres {φ : I→K} {i j : K} (U : Finset (Fibre φ i)) (V' : Finset (Fibre φ j)):=liftFibre U∪liftFibre V'

omit [DecidableEq I] [DecidableEq K] in
theorem lift_spec {φ : I→K} {k : K} (U : Finset (Fibre φ k)) (x : I) :
    x∈liftFibre U ↔ ∃ hx : φ x=k,(⟨x,hx⟩ : Fibre φ k)∈U := by
  constructor
  · intro h;obtain ⟨y,hy,rfl⟩:=mem_map.mp h;exact ⟨y.property,hy⟩
  · rintro ⟨hx,h⟩;exact mem_map.mpr ⟨⟨x,hx⟩,h,rfl⟩

omit [DecidableEq K] in
theorem pair_bill {φ : I→K} {i j : K} (ne : i≠j) (w : V I) (U : Finset (Fibre φ i)) (V' : Finset (Fibre φ j)) :
    value w (twoFibres U V')=(∑ x∈U,w x.val)+∑ y∈V',w y.val := by
  have dis : Disjoint (liftFibre U) (liftFibre V') := by
    apply Finset.disjoint_left.mpr
    intro x h g;exact ne (((lift_spec _ _).mp h).choose.symm.trans ((lift_spec _ _).mp g).choose)
  unfold value twoFibres;rw [sum_union dis];simp [liftFibre]

variable [Fintype I] {E : I→I→Prop} [DecidableRel E]
def seenFibre (E : I→I→Prop) [DecidableRel E] (φ : I→K) (z : I) (a : K) :=
  univ.filter (fun x : Fibre φ a=>E z x)

theorem slice_maximum (sy : Symmetric E) (tf : TriangleFree E) (φ : I→K) (w : V I) {d : ℝ} (z : I)
    (degree : row (matrixOf E) w z=d) (high : ∀ F : Finset I,Independent E F → value w F≤d)
    {a b : K} (ne : a≠b)
    (stable : ∀ i j,(φ i=a ∧ φ j=a) ∨ (φ i=b ∧ φ j=b) → ¬E i j)
    (reserve : ∀ i j,(φ i=a ∨ φ i=b) → E z j → φ j≠a → φ j≠b → ¬E i j)
    (U : Finset (Fibre φ a)) (V' : Finset (Fibre φ b))
    (clean : ∀ i∈U,∀ j∈V',¬E i j) :
    (∑ i∈U,w i.val)+(∑ j∈V',w j.val)≤(∑ i∈seenFibre E φ z a,w i.val)+∑ j∈seenFibre E φ z b,w j.val := by
  let T:=univ.filter (fun x=>φ x=a ∨ φ x=b)
  let W:=twoFibres U V'
  have sub : W⊆T := by
    intro x hx;apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with l|r
    · exact Or.inl ((lift_spec _ _).mp l).choose
    · exact Or.inr ((lift_spec _ _).mp r).choose
  have ind : Independent E W := by
    intro i hi j hj
    rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with k|k
    · exact stable _ _ (Or.inl ⟨((lift_spec _ _).mp h).choose,((lift_spec _ _).mp k).choose⟩)
    · obtain ⟨ih,iu⟩:=(lift_spec _ _).mp h;obtain ⟨jh,jv⟩:=(lift_spec _ _).mp k
      exact clean ⟨i,ih⟩ iu ⟨j,jh⟩ jv
    · obtain ⟨ih,iv⟩:=(lift_spec _ _).mp h;obtain ⟨jh,ju⟩:=(lift_spec _ _).mp k
      exact fun e=>clean ⟨j,jh⟩ ju ⟨i,ih⟩ iv (sy e)
    · exact stable _ _ (Or.inr ⟨((lift_spec _ _).mp h).choose,((lift_spec _ _).mp k).choose⟩)
  have low:=neighbour_substitute sy tf w high z degree T W sub ind (by
    intro i hi j edge out
    apply reserve i j (mem_filter.mp hi).2 edge
    · intro eq;exact out (mem_filter.mpr ⟨mem_univ _,Or.inl eq⟩)
    · intro eq;exact out (mem_filter.mpr ⟨mem_univ _,Or.inr eq⟩))
  have sets : ((univ.filter (E z))∩T)=twoFibres (seenFibre E φ z a) (seenFibre E φ z b) := by
    ext x;simp [T,twoFibres,lift_spec,seenFibre,and_or_left,and_comm]
  rw [←pair_bill ne,←pair_bill ne,←sets];exact low
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.lift_spec
#print axioms SparseHalfSuite.Graphon.pair_bill
#print axioms SparseHalfSuite.Graphon.slice_maximum

