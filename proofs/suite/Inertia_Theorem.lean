import Inertia_ComponentMap
open Relation Finset R3Spectral
namespace SparseHalfSuite.InertiaTheorem
open Schur CycleIndex PentagonFrame Minimum PathStructure TreeBags FiniteCheck.Pentagon
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- Every vertex has a neighbor in a connected graph containing an edge. -/
theorem incident (A : M J) (tf : R4Sphere.TF A) (connected : ∀ u v,ReflTransGen (fun i j=>A i j=1) u v)
    {a b : J} (edge : A a b=1) (v : J) : ∃ t,A t v=1 := by
  by_contra! h
  have only (u : J) : u=v := by
    have chain := connected v u
    induction chain with
    | refl=>rfl
    | @tail x y _ link eq=>exact (h y ((tf.symmetry y x).trans link |> fun z=>eq ▸ z)).elim
  exact h a (only b ▸ edge)

/-- A finite simple triangle-free quotient and a surjective complete blow-up map. -/
def TenSiteModel (A : M J) : Prop := ∃ (H : Type) (_ : Fintype H) (B : M H),
    R4Sphere.TF B ∧ Fintype.card H≤10 ∧ ∃ f : J→H,Function.Surjective f ∧ ∀ i j,A i j=B (f i) (f j)

omit [DecidableEq J] in
theorem model_of_labels {K : Type} [DecidableEq K] (A : M J) (tf : R4Sphere.TF A) (lab : J→K)
    (bound : (univ.image lab).card≤10) (twins : ∀ i j,lab i=lab j → ∀ t,A t i=A t j) :
    TenSiteModel A := by
  classical
  let S := univ.image lab
  let f (i : J) : S := ⟨lab i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have onto : Function.Surjective f := by
    intro k;obtain ⟨v,_,eq⟩ := mem_image.mp k.property;exact ⟨v,Subtype.ext eq⟩
  let rep (k : S) := (onto k).choose
  let B (i j : S) := A (rep i) (rep j)
  have old t j : A t (rep (f j))=A t j := twins _ _ (congrArg Subtype.val (onto (f j)).choose_spec) t
  refine ⟨S,inferInstance,B,⟨fun i j=>tf.symmetry _ _,fun i j=>tf.entries _ _,fun i=>tf.diagonal _,fun i j k=>tf.triangle _ _ _⟩,
    (Fintype.card_coe S).trans_le bound,f,onto,?_⟩
  intro i j
  change A i j=A (rep (f i)) (rep (f j))
  rw [old,tf.symmetry (rep (f i)),old,tf.symmetry j]

theorem connected_model (A : M J) (tf : R4Sphere.TF A) (index : IndexAtMost 3 (fun x=>form A x x))
    (connected : ∀ u v,ReflTransGen (fun i j=>A i j=1) u v)
    (odd : ∃ n,OddLoop (fun i j=>A i j=1) n) : TenSiteModel A := by
  classical
  obtain ⟨c,pent⟩ := pentagon_of_odd A tf index odd
  have edge : A (c 0) (c 1)=1 := (pent 0 1).trans (if_pos (by decide))
  rcases pentagon_reduction A tf c pent (connected _) with ⟨e,φ,base⟩|⟨lab,identity⟩
  · have size := (contact_order e A tf φ base index).1
    let m := mask e A φ
    have nonzero (v : J) : m v≠0 := by
      intro z
      have empty p : A (φ p) v=0 := (tf.entries _ _).resolve_right (fun k=>by
        have bit := (mask_spec e A φ v p).mpr k
        change (m v).testBit p.val=true at bit
        simp [z] at bit)
      obtain ⟨u,yes⟩ := incident A tf connected edge v
      have absent := (contact_rows e A tf φ base index).1 v empty u
      linarith
    have skip : 0∉univ.image m := fun h=>by obtain ⟨v,_,eq⟩ := mem_image.mp h;exact nonzero v eq
    change ((univ.image m).erase 0).card≤_ at size
    rw [erase_eq_of_notMem skip] at size
    exact model_of_labels A tf m (size.trans (base_plus_extra e)) (fun _ _=>same_mask_rows e A tf φ base index)
  · apply model_of_labels A tf lab ((card_le_univ _).trans (by decide))
    intro i j h t;rw [identity t i,identity t j,h]

/-- Negative index in its variational form: a four-dimensional negative
definite subspace is excluded. The only external input is the small-host bound. -/
theorem physical_bound (A : M J) (tf : R4Sphere.TF A) (index : IndexAtMost 3 (fun x=>form A x x))
    (input : SmallHostBound) {w : V J} (hw : capacities w) : beta A w≤1/50 := by
  classical
  by_cases found : ∃ e,HasBlock A e
  · obtain ⟨e,φ,base⟩ := found;exact small_host_from_block e A tf φ base index input hw
  obtain ⟨lab,edges⟩ := global_map A tf index found
  let F (i j : Fin 5) := adjacent i j=true
  letI : DecidableRel F := fun _ _=>inferInstanceAs (Decidable (_=true))
  have sy : Symmetric F := fun _ _ h=>(properties.1 _ _).trans h
  have ir : Irreflexive F := fun i h=>Bool.false_ne_true ((properties.2.1 i).symm.trans h)
  have free : TriangleFree F := by
    change ∀ i j k : Fin 5,adjacent i j=true → adjacent j k=true → ¬adjacent k i=true
    decide
  have paid := input (Fin 5) F sy ir free (by decide) (push lab w) (push_capacity lab hw)
  apply (hom_bound lab _ hw).trans paid
  intro i j
  rcases tf.entries i j with z|one
  · rw [z];unfold matrixOf;split <;> norm_num
  · have neighbor : F (lab i) (lab j) := edges i j one
    simp [matrixOf,neighbor,one]
end
end SparseHalfSuite.InertiaTheorem
#print axioms SparseHalfSuite.InertiaTheorem.incident
#print axioms SparseHalfSuite.InertiaTheorem.model_of_labels
#print axioms SparseHalfSuite.InertiaTheorem.connected_model
#print axioms SparseHalfSuite.InertiaTheorem.physical_bound
