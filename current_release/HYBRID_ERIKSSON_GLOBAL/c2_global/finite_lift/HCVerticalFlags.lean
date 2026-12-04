import HCPlaneCheck
import HCThinPrice

namespace HybridFiniteLift.HC.Vertical

set_option exponentiation.threshold 2048

theorem word64 : ∀ i : Fin 64, Catalogue.pack 6 (fun j => i.val.testBit j.val) = i.val := by
  set_option maxRecDepth 200000 in decide

def positives (q : Recipe) : List (Fin 64) :=
  (List.finRange 64).filter (fun i => q.positiveMasks.testBit i.val)

def signLane (q : Recipe) (p : Fin 6 → Nat) : Nat :=
  anyBits ((positives q).map (fun i => project full p i.val))

theorem signal (q : Recipe) (p : Fin 6 → Nat) (h : Fin 410) :
    (signLane q p).testBit h.val = q.positiveMasks.testBit (readCode p h.val) := by
  apply bool_ext
  rw [signLane,union_hit]
  constructor
  · rintro ⟨v,hv,hit⟩
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hv
    have pin := (project_hit full h.val i.val p (every_host h) (word64 i)).mp hit
    rw [pin]
    exact (List.mem_filter.mp mem).2
  · intro yes
    let i : Fin 64 := ⟨readCode p h.val,Catalogue.pack_lt 6 _⟩
    refine ⟨project full p i.val,List.mem_map.mpr ⟨i,?_,rfl⟩,?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_finRange _,yes⟩
    · exact (project_hit full h.val i.val p (every_host h) (word64 i)).mpr rfl

theorem perm_signal (q : Recipe) (p : Fin 6 → Nat) (h : Fin 410) (word : Nat) :
    (signLane q (fun i => p (vertex6 word i))).testBit h.val = signFor q (readCode p h.val) word := by
  rw [signal]
  simp only [signFor,readCode,Catalogue.pack_bit]

theorem owner_range (q : Recipe) (hq : q ∈ actual) : owner q.rootCode < 38 := by
  simp only [actual,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> decide

def ownerFin (q : Recipe) : Fin 38 := ⟨(owner q.rootCode)%38,Nat.mod_lt _ (by decide)⟩

structure Events where
  marked : Nat
  agree : Nat
  mono : Nat

def makeEvents (q : Recipe) (d : Geometry) (edge : Nat) (r : Fin 720) : Events :=
  let w := rankedWords.getD r.val 0
  let L := signLane q (fun i => d.left (vertex6 w i))
  let R := signLane q (fun i => d.right (vertex6 w i))
  let marked := classLane d (ownerFin q)
  let agree := marked &&& (full ^^^ (L ^^^ R))
  ⟨marked,agree,agree &&& edge⟩

def contribution (e : Events) (h : Fin 410) : Int :=
  320000 * ((e.mono.testBit h.val).toNat : Int) - 29851 * ((e.marked.testBit h.val).toNat : Int)
    + 289664 * (2*((e.agree.testBit h.val).toNat : Int)-((e.marked.testBit h.val).toNat : Int))

theorem marked_eq (q : Recipe) (hq : q ∈ actual) (d : Geometry) (h : Fin 410) (valid : classesComplete d) :
    (classLane d (ownerFin q)).testBit h.val=true ↔ (classAt d h).val = owner q.rootCode := by
  rw [class_at d h valid]
  have val : (ownerFin q).val = owner q.rootCode := Nat.mod_eq_of_lt (owner_range q hq)
  exact ⟨fun e => (congrArg Fin.val e).symm.trans val,fun e => Fin.ext (val.trans e.symm)⟩

theorem event_price (q : Recipe) (hq : q ∈ actual) (d : Geometry) (edge : Nat) (h : Fin 410)
    (valid : classesComplete d) (r : Fin 720) :
    contribution (makeEvents q d edge r) h =
    if (classAt d h).val = owner q.rootCode then
      tickFromWord q q.rootCode (rankedWords.getD r.val 0) (readCode d.left h.val) (readCode d.right h.val)
        (edge.testBit h.val) else 0 := by
  have marked := marked_eq q hq d h valid
  cases hm : (classLane d (ownerFin q)).testBit h.val <;>
    cases hl : signFor q (readCode d.left h.val) (rankedWords.getD r.val 0) <;>
    cases hr : signFor q (readCode d.right h.val) (rankedWords.getD r.val 0) <;>
    cases he : edge.testBit h.val <;>
    simp_all [contribution,makeEvents,Nat.testBit_and,Nat.testBit_xor,perm_signal,every_host,tickFromWord]

end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.event_price
