import ThirdHexLoss
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon
noncomputable section
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}


open Hexagon.Two ColourWalk

def spine : Hub→Hub→Prop
  | .inl _,.inl _=>False
  | .inl a,.inr p | .inr p,.inl a=>a=p.1
  | .inr p,.inr q=>p.1≠q.1
instance (i j) : Decidable (spine i j):=by
  rcases i with _|_ <;> rcases j with _|_ <;> unfold spine <;> infer_instance
theorem level_path : ∀ i j,spine i j ↔ levelAdj (height i) (height j):=by decide +kernel
theorem parts : ∀ d e, group d (.inl e)=d ∧ Two.block d e≠d ∧
    ∀ a, Two.block d a≠Two.block d e ↔ a≠e:=by decide +kernel

namespace Ground
variable (h : Ground E w t φ)
include h

theorem transfer (k l : Fin 3) (live : RealEdge E φ k) (off : k≠l) {z z' x : I}
    (a : φ z=core k) (b : φ z'=core k) (c : φ x=core l) (edge : E z x) :
    E z' x := by
  apply (h.fixed _ live _ _ _ a b _).mp edge
  rw [c]
  exact (different k l off).imp (congrArg core) (congrArg core)

theorem joined (k l : Fin 3) (one : RealEdge E φ k) (two : RealEdge E φ l)
    (off : k≠l) {x y : I} (hx : φ x=core k) (hy : φ y=core l) : E x y := by
  obtain ⟨z,u,hz,hu,e⟩:=h.pair k l one off
  have v:=h.transfer k l one off hz hx hu e
  exact h.sy (h.transfer l k two off.symm hu hy hx (h.sy v))

theorem arms (k : Fin 3) (live : RealEdge E φ k) :
    ∃ (q z : Bool→I), (∀ s,φ (q s)=side k s) ∧ E (q false) (q true) ∧
      (∀ a,φ (z a)=core k) ∧ ∀ a s,E (z a) (q s) ↔ a=s := by
  obtain ⟨x,y,e⟩:=live
  obtain ⟨u,hu,f⟩:=touch h.sy h.maxi h.atlas k false x.val x.property
  obtain ⟨v,hv,g⟩:=touch h.sy h.maxi h.atlas k true y.val y.property
  refine ⟨fun s=>if s then y.val else x.val,fun s=>if s then v else u,?_,e,?_,?_⟩
  · intro s
    cases s
    · exact x.property
    · exact y.property
  · intro s
    cases s <;> assumption
  · intro a b
    cases a <;> cases b
    · exact ⟨fun _=>rfl,fun _=>f⟩
    · exact ⟨fun d=>False.elim (h.tf _ _ _ f e (h.sy d)),fun h=>by contradiction⟩
    · exact ⟨fun d=>False.elim (h.tf _ _ _ d e (h.sy g)),fun h=>by contradiction⟩
    · exact ⟨fun _=>rfl,fun _=>g⟩

theorem same_hub (j : Fin 3) {x y : I} (a : φ x=core j) (b : φ y=core j) : ¬ E x y := by
  intro adj
  exact distinct_patterns _ (a ▸ b ▸ h.atlas.edge _ _ adj)

theorem bridge (d : Fin 3) (both : ∀ b,RealEdge E φ (Two.block d b)) :
    ∃ m : Bool→I,(∀ s, φ (m s)=core d) ∧
    ∀ a b x,φ x=core (Two.block d b)→ (E (m a) x ↔ a=b) := by
  choose z m c htag edge using fun b=>h.pair (Two.block d b) d (both b) (parts d b).2.1
  refine ⟨m,htag,?_⟩
  intro a b x hx
  constructor
  · intro e
    by_contra ne
    have link:=h.joined _ _ (both a) (both b) ((parts d b).2.2 a |>.mpr ne) (c a) hx
    exact h.tf _ _ _ (edge a) e (h.sy link)
  · rintro rfl
    exact h.sy (h.transfer _ _ (both a) (parts d a).2.1 (c a) hx (htag a) (edge a))
end Ground

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.level_path
#print axioms SparseHalfSuite.Graphon.Third.Six.parts
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.transfer
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.joined
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.arms
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.same_hub
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.bridge
