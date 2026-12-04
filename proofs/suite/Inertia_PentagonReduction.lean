import Inertia_PentagonPattern
open R3Spectral
namespace SparseHalfSuite.PentagonFrame
open Schur FiniteCheck.Pentagon
noncomputable section
variable {J : Type}

theorem pentagon_reduction (A : M J) (tf : R4Sphere.TF A) (c : Fin 5→J)
    (pent : ∀ i j,A (c i) (c j)=bit (adjacent i j))
    (reachable : ∀ v,Relation.ReflTransGen (fun i j=>A i j=1) (c 0) v) :
    (∃ e,HasBlock A e) ∨ ∃ lab : J→Fin 5,∀ u v,A u v=bit (adjacent (lab u) (lab v)) := by
  classical
  by_cases found : ∃ e,HasBlock A e
  · exact Or.inl found
  apply Or.inr
  have noSingleton (v : J) (r : Fin 5) (eq : trace A c v=singleton r) : False := by
    apply found
    refine ⟨.pendant,embed_pattern .pendant A tf c pent v v (placement .pendant r false) ?_⟩
    intro i j
    rw [eq,tf.diagonal]
    simpa using pendant_copy r i j
  have noGap (u v : J) (r : Fin 5) (hu : trace A c u=pair r)
      (edge : A u v=1) (hv : ∀ i,trace A c v i=false) : False := by
    apply found
    refine ⟨.twoStep,embed_pattern .twoStep A tf c pent u v (placement .twoStep r false) ?_⟩
    intro i j;rw [hu,funext hv,edge]
    simpa using two_step_copy r i j
  have root : trace A c (c 0)=pair 0 := by
    funext p;unfold trace pair;rw [pent,(properties.1 p 0)]
    cases h : adjacent 0 p <;> simp [h,bit]
  have types (v : J) : ∃ r,trace A c v=pair r := by
    have chain := reachable v
    induction chain with
    | refl=>exact ⟨0,root⟩
    | @tail a b _ ab ih=>
      obtain ⟨r,val⟩ := ih
      rcases trace_cases A tf c pent b with empty|⟨s,singletonCase⟩|paired
      · exact (noGap a b r val ab empty).elim
      · exact (noSingleton b s singletonCase).elim
      · exact paired
  let lab (v : J) := (types v).choose
  have typ v : trace A c v=pair (lab v) := (types v).choose_spec
  refine ⟨lab,fun u v=>?_⟩
  cases touch : adjacent (lab u) (lab v) with
  | false=>
    obtain ⟨p,hu,hv⟩ := common_neighbor _ _ touch
    have ue : A (c p) u=1 := of_decide_eq_true ((congrFun (typ u) p).trans hu)
    have ve : A v (c p)=1 := (tf.symmetry _ _).trans (of_decide_eq_true ((congrFun (typ v) p).trans hv))
    have z := tf.triangle (c p) u v;rw [ue,ve] at z
    simpa [bit] using z
  | true=>
    rcases tf.entries u v with absent|present
    · exfalso;apply found
      obtain ⟨flip,fits⟩ := missing_copy _ _ touch
      refine ⟨.missing,embed_pattern .missing A tf c pent u v (placement .missing (lab u) flip) ?_⟩
      intro i j
      rw [typ u,typ v,absent]
      simpa using fits i j
    · exact present
end
end SparseHalfSuite.PentagonFrame
#print axioms SparseHalfSuite.PentagonFrame.pentagon_reduction
