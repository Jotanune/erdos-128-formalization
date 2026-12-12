import HexPoles
import ThirdBorderSmall
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon Vega
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}

omit [Fintype I] in
theorem decomposition (s : V (Sites I)) :
    profile (fun i=>s (.inl i)) (fun i=>s (.inr (west i))) (fun i=>s (.inr (east i)))
      (s (.inr (axis 0))) (s (.inr (axis 1))) = s := by
  funext v
  rcases v with v|v|v|v
  · rfl
  · rfl
  · rfl
  · fin_cases v <;> rfl

variable [DecidableEq I]
namespace Ground
variable (h : Ground E w t φ)
include h
theorem crossing (k : Fin 3) (live : RealEdge E φ k) (z : I) (b : Bool)
    (j l : Fin 3) (off : j≠l) :
    ∃ i q,tint k φ i=j ∧ tint k φ q=l ∧ 0<share E φ w k z b (.inl i) ∧
      0<share E φ w k z b (.inl q) ∧ 0 < innerMatrix E φ k i q:=by
  obtain ⟨x,y,hx,edge,hy,meet⟩:=h.arms k live
  have pick (i q : I) (ci : inCore k (φ i)) (cq : inCore k (φ q)) (e : E i q) :
      ∃ s r,tint k φ s=tint k φ i ∧ tint k φ r=tint k φ q ∧
      0<share E φ w k z b (.inl s) ∧ 0<share E φ w k z b (.inl r) ∧
      0 < innerMatrix E φ k s r := by
    refine ⟨i,q,rfl,rfl,share_pos _ h.pos (core_identified z b ci),
      share_pos _ h.pos (core_identified z b cq),?_⟩
    have d : insideAdj E φ k i q:=⟨ci,cq,e⟩
    simp [innerMatrix,matrixOf,d]
  have ix : inCore k (φ (x false)):=Or.inl (hx false)
  have iq : inCore k (φ (x true)):=Or.inr (Or.inl (hx true))
  have iz (a) : inCore k (φ (y a)):=Or.inr (Or.inr (hy a))
  have x0:=(tint_cases (φ:=φ) k (x false)).1 (hx false)
  have x1:=(tint_cases (φ:=φ) k (x true)).2.1 (hx true)
  have y2 (a):=(tint_cases (φ:=φ) k (y a)).2.2 (hy a)
  have a:=pick _ _ ix iq edge
  have d:=pick _ _ iq ix (h.sy edge)
  have e:=pick _ _ (iz false) ix ((meet false false).mpr rfl)
  have f:=pick _ _ ix (iz false) (h.sy ((meet false false).mpr rfl))
  have g:=pick _ _ (iz true) iq ((meet true true).mpr rfl)
  have r:=pick _ _ iq (iz true) (h.sy ((meet true true).mpr rfl))
  simp only [x0,x1,y2] at a d e f g r
  fin_cases j <;> fin_cases l <;> first | exact a | exact d | exact e | exact f | exact g | exact r | exact False.elim (off rfl)

theorem setup (k : Fin 3) (live : RealEdge E φ k) (alone : ∀ l,l≠k → ¬RealEdge E φ l)
    {z : I} (hz : φ z=core k) (b : Bool) (start : 0<share E φ w k z b (.inr (axis 0))) :
    let s:=share E φ w k z b
    Border.Setup (innerMatrix E φ k) (tint k φ) (fun i=>s (.inl i))
      (fun i=>s (.inr (west i))) (fun i=>s (.inr (east i)))
      (s (.inr (axis 0))) (s (.inr (axis 1))) := by
  intro s
  refine ⟨?_,h.inner_symm k,inner_bounds E φ k,h.inner_pure k,h.inner_free k,
    h.crossing k live z b,h.poles k live hz b false,h.poles k live hz b true,start,?_⟩
  · rw [decomposition]
    exact push_capacity _ h.law
  · rw [decomposition]
    exact h.harvest _ _ (h.projection k live alone hz b)
end Ground

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.decomposition
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.crossing
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.setup
