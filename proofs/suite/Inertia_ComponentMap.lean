import Inertia_PentagonReduction
import Inertia_ShortestOdd
open Relation Finset R3Spectral
namespace SparseHalfSuite.PentagonFrame
open Schur CycleIndex PathStructure FiniteCheck.Pentagon
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]

theorem component_map (A : M J) (tf : R4Sphere.TF A) (root : J)
    (connected : ∀ i j,ReflTransGen (fun a b=>A a b=1) i j)
    (index : IndexAtMost 3 (fun x=>form A x x)) (none : ¬∃ e,HasBlock A e) :
    ∃ lab : J→Fin 5,∀ i j,A i j=1 → adjacent (lab i) (lab j)=true := by
  classical
  by_cases odd : ∃ n,OddLoop (fun i j=>A i j=1) n
  · obtain ⟨c,pent⟩ := pentagon_of_odd A tf index odd
    rcases pentagon_reduction A tf c pent (connected _) with found|⟨lab,equal⟩
    · exact (none found).elim
    · refine ⟨lab,fun i j edge=>?_⟩
      have h := (equal i j).symm.trans edge
      cases p : adjacent (lab i) (lab j) <;> simp_all [bit]
  · have sy : Symmetric (fun i j=>A i j=1) := fun _ _ h=>(tf.symmetry _ _).trans h
    obtain ⟨side,opposite⟩ := parity_coloring sy root (connected root) (fun n h=>odd ⟨n,h⟩)
    let target (b : Bool) : Fin 5 := if b then 1 else 0
    have link : ∀ a b : Bool,a≠b → adjacent (target a) (target b)=true := by decide
    exact ⟨fun i=>target (side i),fun i j h=>link _ _ (opposite i j h)⟩

theorem global_map (A : M J) (tf : R4Sphere.TF A)
    (index : IndexAtMost 3 (fun x=>form A x x)) (none : ¬∃ e,HasBlock A e) :
    ∃ lab : J→Fin 5,∀ i j,A i j=1 → adjacent (lab i) (lab j)=true := by
  classical
  let E i j := A i j=1
  have sy : Symmetric E := fun _ _ h=>(tf.symmetry _ _).trans h
  let C : Setoid J := ⟨ReflTransGen E,fun a=>ReflTransGen.refl,
    fun h=>ReflTransGen.symmetric sy h,fun p q=>p.trans q⟩
  let rep (v : J) := (Quotient.mk C v).out
  have reached (v : J) : ReflTransGen E (rep v) v := @Quotient.exact _ C _ _ (Quotient.out_eq _)
  have pick (a : J) : ∃ lab : Component E a→Fin 5,∀ i j,E i.val j.val → adjacent (lab i) (lab j)=true := by
    let B (i j : Component E a) := A i.val j.val
    have child : R4Sphere.TF B := ⟨fun i j=>tf.symmetry _ _,fun i j=>tf.entries _ _,
      fun i=>tf.diagonal _,fun i j k=>tf.triangle _ _ _⟩
    refine component_map B child ⟨a,.refl⟩ (component_connected sy a) (index_pull A Subtype.val 3 index) ?_
    rintro ⟨e,φ,h⟩
    exact none ⟨e,Subtype.val ∘ φ,h⟩
  let localLab (a v : J) : Fin 5 := if h : ReflTransGen E a v then (pick a).choose ⟨v,h⟩ else 0
  refine ⟨fun v=>localLab (rep v) v,fun i j e=>?_⟩
  have eq : rep i=rep j := congrArg (fun q : Quotient C=>q.out)
    (@Quotient.sound _ C i j (ReflTransGen.single e))
  have hi := reached i
  have hj : ReflTransGen E (rep i) j := hi.tail e
  change adjacent (localLab (rep i) i) (localLab (rep j) j)=true
  rw [←eq];simp only [localLab,dif_pos hi,dif_pos hj]
  exact (pick (rep i)).choose_spec ⟨i,hi⟩ ⟨j,hj⟩ e
end
end SparseHalfSuite.PentagonFrame
#print axioms SparseHalfSuite.PentagonFrame.component_map
#print axioms SparseHalfSuite.PentagonFrame.global_map
