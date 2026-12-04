import HCHostZero
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def noEdgeIsolate {V : Type*} (H : TFGraph V) : Prop :=
  ∀ x y z, H.edge x y = true → H.edge x z = false → H.edge y z = true

theorem hasEdgeIsolate (q : Recipe) (h : q ∈ actual) :
    ∃ i j k : Fin 6, i<j ∧ i<k ∧ j<k ∧
    ((expectedEdge q i j = true ∧ expectedEdge q i k = false ∧ expectedEdge q j k = false) ∨
     (expectedEdge q i k = true ∧ expectedEdge q i j = false ∧ expectedEdge q j k = false) ∨
     (expectedEdge q j k = true ∧ expectedEdge q i j = false ∧ expectedEdge q i k = false)) := by
  simp only [actual,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> decide

theorem omit_complete (q : Recipe) (h : q ∈ actual) (H : TFGraph Positions) (absent : noEdgeIsolate H) :
    orbit8 (host q threshold cap) H = 0 := by
  have none (r : Fin 6 → Positions) : mark q H r = false := by
    apply decide_eq_false
    intro full
    obtain ⟨i,j,k,hij,hik,hjk,alt⟩ := hasEdgeIsolate q h
    have ij := full i j hij
    have ik := full i k hik
    have jk := full j k hjk
    rcases alt with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · have clash := absent (r i) (r j) (r k) (ij.trans a) (ik.trans b)
      rw [jk.trans c] at clash
      contradiction
    · have clash := absent (r i) (r k) (r j) (ik.trans a) (ij.trans b)
      rw [H.symm (r k) (r j),jk.trans c] at clash
      contradiction
    · have clash := absent (r j) (r k) (r i) (jk.trans a) ((H.symm _ _).trans (ij.trans b))
      rw [H.symm (r k) (r i),ik.trans c] at clash
      contradiction
  rw [exact_price q _ h]
  simp [rawTotal,tick,none]

theorem noEI0 : noEdgeIsolate (Catalogue.representative 0) := by unfold noEdgeIsolate; decide

theorem noEI5 : noEdgeIsolate (Catalogue.representative 5) := by unfold noEdgeIsolate; decide

theorem noEI27 : noEdgeIsolate (Catalogue.representative 27) := by unfold noEdgeIsolate; decide

theorem noEI201 : noEdgeIsolate (Catalogue.representative 201) := by unfold noEdgeIsolate; decide

theorem noEI409 : noEdgeIsolate (Catalogue.representative 409) := by unfold noEdgeIsolate; decide

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.omit_complete
