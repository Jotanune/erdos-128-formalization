import Rigidity_HexagonSingleMass
import Rigidity_ThreeColourLevels
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction Transport ColourWalk
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

abbrev CoreNode {I : Type} (φ : I→Fin 9):=Σ k : Fin 3,Fibre φ (core k)
def arc (E : I→I→Prop) (φ : I→Fin 9) (x y : CoreNode φ) := y.1=x.1+1 ∧ E x.2.val y.2.val
def potential (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (w : V I) (x : CoreNode φ) :=
  push φ w (core x.1)+fibreField E φ w x.2.val (core (x.1+1))

theorem third_hub : ∀ k j,Disjoint (patterns (core k)) (patterns j) → Disjoint (patterns (core (k+1))) (patterns j) → j=core (k+2) := by decide +kernel

omit [Fintype I] [DecidableEq I] [DecidableRel E] in
theorem core_compare (sy : Symmetric E) {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ)
    (maxi : ∀ x y,x≠y → ¬E x y → ∃ z,E x z ∧ E y z) (x y : CoreNode φ) (next : y.1=x.1+1) :
    arc E φ x y ∨ ∃ u,arc E φ y u ∧ arc E φ u x := by
  by_cases hit : E x.2.val y.2.val
  · exact Or.inl ⟨next,hit⟩
  have diff : x.2.val≠y.2.val := by
    intro eq;have tags:=x.2.property.symm.trans ((congrArg φ eq).trans y.2.property)
    rw [next] at tags
    exact (by decide : ∀ k,core k≠core (k+1)) _ tags
  obtain ⟨v,xv,yv⟩:=maxi _ _ diff hit
  have a:=m.edge _ _ xv;have b:=m.edge _ _ yv
  rw [x.2.property] at a;rw [y.2.property,next] at b
  let u : CoreNode φ:=⟨x.1+2,⟨v,third_hub _ _ a b⟩⟩
  refine Or.inr ⟨u,⟨?_,yv⟩,⟨?_,sy xv⟩⟩
  · change x.1+2=y.1+1;rw [next,(rotation x.1).1]
  · exact (rotation x.1).2.2.1.symm

theorem arc_price (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (law : capacities w) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (r : Fin 3→ℝ)
    (priced : ∀ k,∀ z : Fibre φ (core k),missMass E φ w k z.val=r k)
    (x y : CoreNode φ) (e : arc E φ x y) : potential E φ w y+r x.1≤potential E φ w x := by
  obtain ⟨next,edge⟩:=e
  have d:=core_degree m w law reg high x.1 x.2;rw [priced] at d
  have cross:=adjacent_fields sy tf (φ:=φ) w law.1 edge (core (x.1+2))
  unfold potential;rw [congrArg (fun k=>push φ w (core k)) next,congrArg (fun k=>fibreField E φ w y.2.val (core (k+1))) next,(rotation x.1).1];unfold coreDegree at d
  linarith only [d,cross,cyclic_mass (push φ w) x.1]

theorem tiny_paths (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (law : capacities w) (pos : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (z : ∀ k,Fibre φ (core k)) (d : Fin 3)
    (off : ¬RealEdge E φ d) (act₁ : RealEdge E φ (d+1)) (act₂ : RealEdge E φ (d+2)) :
    ∀ x,¬arrives (arc E φ) 6 x := by
  let b (i : Fin 3):=push φ w (core i)
  have prices:=fun k=>local_prices sy tf m w pos reg high k (z k)
  choose r const facts using prices
  have bpos (j : Fin 3) : 0<b j := by
    change 0<push φ w (core j);rw [←fibre_total]
    exact (pos (z j).val).trans_le (single_le_sum (f:=fun a : Fibre φ (core j)=>w a.val) (fun u _=>law.1 _) (mem_univ (z j)))
  have l : b (d+1)/2≤r (d+1):=(facts _).2.2.1 act₁
  have h : b (d+2)/2≤r (d+2):=(facts _).2.2.1 act₂
  have zero:= (facts d).2.2.2 off
  have min₁:=(core_lower sy tf m w reg high d (z d)).1
  rw [core_degree m w law reg high,const,zero] at min₁
  have cyc : b d+b (d+1)+b (d+2)=totalCore (push φ w):=cyclic_mass (push φ w) d
  have minb : b d≤b (d+2):=by change b (d+1)≤totalCore (push φ w)-2*b d+0 at min₁;linarith
  have big (i : Fin 3) : b i<2*(r 0+r 1+r 2) := by
    have period : r d+r (d+1)+r (d+2)=r 0+r 1+r 2 := by
      fin_cases d
      · rfl
      · change r 1+r 2+r 0=_;ring
      · change r 2+r 0+r 1=_;ring
    rcases (by decide : ∀ i d : Fin 3,i=d ∨ i=d+1 ∨ i=d+2) i d with eq|eq|eq <;> rw [eq] <;>
      linarith only [minb,period,l,h,zero,bpos (d+1),bpos (d+2)]
  apply short_paths _ Sigma.fst (potential E φ w) b r (fun x y e=>⟨e.1,arc_price sy tf m w law reg high r const x y e⟩) _ _ big
  · intro x;change b x.1≤b x.1+fibreField E φ w x.2.val (core (x.1+1))
    apply le_add_of_nonneg_right;apply sum_nonneg;intro i _;split_ifs <;> first | exact law.1 _ | rfl
  · intro x;exact add_le_add_left (field_budget (E:=E) (φ:=φ) w law.1 x.2.val (core (x.1+1))) _
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.third_hub
#print axioms SparseHalfSuite.Graphon.Hexagon.core_compare
#print axioms SparseHalfSuite.Graphon.Hexagon.arc_price
#print axioms SparseHalfSuite.Graphon.Hexagon.tiny_paths

