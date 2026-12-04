import HCVerticalSample
import HCBooks

namespace HybridFiniteLift.HC.Vertical

def GeometryOK (d : Geometry) (edges : Positions → Positions → Nat) (a y : Positions) : Prop :=
  classesComplete d ∧
  (∀ i : Fin 6,posLane d i a=0 ∧ posLane d i y=0) ∧
  (∀ i j : Fin 6,i≠j → ∀ v : Positions,posLane d i v &&& posLane d j v=0) ∧
  (∀ i : Fin 6,choose (posLane d i) (fun v => edges v a)=d.left i) ∧
  (∀ i : Fin 6,choose (posLane d i) (fun v => edges v y)=d.right i) ∧
  (∀ t : Fin 15,choose (posLane d (lhs t)) (fun v => choose (posLane d (rhs t)) (edges v)) =
    choose (classLane d) (fun k => if Catalogue.raw 6 (coreMatrices.getD k.val 0) (lhs t) (rhs t) then full else 0))

theorem bool_ext {x y : Bool} (i : x=true ↔ y=true) : x=y := by cases x <;> cases y <;> simp_all

theorem geometry_paid (d : Geometry) (edges : Positions → Positions → Nat)
    (a : Positions) (b : Fin 7) (h : Fin 410) (G : TFGraph Positions)
    (honest : ∀ i j,(edges i j).testBit h.val=G.edge i j)
    (geom : GeometryOK d edges a (otherSlot a b)) :
    ∃ p : Equiv.Perm (Fin 6), reindexProfile (profileOf G (rootSlot a b) a (otherSlot a b)) p =
      compressedProfile (coreMatrices.getD (classAt d h).val 0) (all_core_valid (classAt d h))
      (readCode d.left h.val) (readCode d.right h.val) (G.edge a (otherSlot a b)) := by
  obtain ⟨cl,avoid,disj,mA,mB,core⟩ := geom
  let r := rootAt d h
  have inj : Function.Injective r := by
    intro i j eq
    by_contra diff
    have vi : (posLane d i (r i)).testBit h.val=true := (root_at d h i _).mpr rfl
    have vj : (posLane d j (r i)).testBit h.val=true := (root_at d h j _).mpr eq
    have contrad := congrArg (fun z : Nat => z.testBit h.val) (disj i j diff (r i))
    simp only [Nat.testBit_and,vi,vj,Nat.zero_testBit] at contrad
    contradiction
  have av (i : Fin 6) : r i ≠ a ∧ r i ≠ otherSlot a b := by
    constructor
    · intro eq
      have c := (root_at d h i a).mpr eq.symm
      rw [(avoid i).1] at c
      simp only [Nat.zero_testBit] at c
      contradiction
    · intro eq
      have c := (root_at d h i (otherSlot a b)).mpr eq.symm
      rw [(avoid i).2] at c
      simp only [Nat.zero_testBit] at c
      contradiction
  obtain ⟨p,hp⟩ := complement_perm a b r inj av
  let cw := coreMatrices.getD (classAt d h).val 0
  have upper (t : Fin 15) : G.edge (r (lhs t)) (r (rhs t)) = Catalogue.raw 6 cw (lhs t) (rhs t) := by
    have x := choose_edge (posLane d (lhs t)) (posLane d (rhs t)) edges h.val _ _
      (root_at d h (lhs t)) (root_at d h (rhs t))
    rw [core t] at x
    have y := choose_hit (classLane d)
      (fun k => if Catalogue.raw 6 (coreMatrices.getD k.val 0) (lhs t) (rhs t) then full else 0)
      h.val _ (class_at d h cl)
    apply bool_ext
    rw [←honest]
    refine x.symm.trans (y.trans ?_)
    change ((if Catalogue.raw 6 cw (lhs t) (rhs t) then full else 0)).testBit h.val=true ↔ _
    cases g : Catalogue.raw 6 cw (lhs t) (rhs t) <;> simp [g,every_host]
  refine ⟨p,profile_ext ?_ ?_ ?_ rfl⟩
  · intro i j
    change G.edge (rootSlot a b (p i)) (rootSlot a b (p j)) = Catalogue.raw 6 cw i j
    rw [hp i,hp j]
    by_cases id : i=j
    · subst j
      rw [G.loopless,(all_core_valid (classAt d h)).2.1]
    · rcases pair_decode i j id with ⟨f,g⟩|⟨f,g⟩
      · simpa only [f,g] using upper (positionPair i j)
      · have tmp := upper (positionPair i j)
        rw [f,g] at tmp
        exact (G.symm _ _).trans (tmp.trans ((all_core_valid (classAt d h)).1 _ _))
  · intro i
    change G.edge (rootSlot a b (p i)) a = (readCode d.left h.val).testBit i.val
    rw [hp,readCode,Catalogue.pack_bit]
    apply bool_ext
    have e := choose_hit (posLane d i) (fun v => edges v a) h.val _ (root_at d h i)
    rw [mA i,honest] at e
    exact e.symm
  · intro i
    change G.edge (rootSlot a b (p i)) (otherSlot a b) = (readCode d.right h.val).testBit i.val
    rw [hp,readCode,Catalogue.pack_bit]
    apply bool_ext
    have e := choose_hit (posLane d i) (fun v => edges v (otherSlot a b)) h.val _ (root_at d h i)
    rw [mB i,honest] at e
    exact e.symm

end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.geometry_paid
