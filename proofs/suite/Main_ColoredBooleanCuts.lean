import Main_ColoredFlagCuts
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
inductive ColourMove where
  | left | right | neighbour | unionPair | oppositeLR | oppositeRL
  deriving Fintype, DecidableEq

def recolour (c : ColourMove) (old near far : Bool):Bool:=
  match c with
  | .left=>near || old
  | .right=> (!near) && old
  | .neighbour=>near
  | .unionPair=>near || far
  | .oppositeLR=>if near then true else if far then false else old
  | .oppositeRL=>if near then false else if far then true else old

def needsEdge : ColourMove→Bool
  | .oppositeLR | .oppositeRL=>true
  | _=>false

def deltaNumerator (e old₁ old₂ new₁ new₂ : Bool):ℤ:=
  if e then (if new₁=new₂ then 1 else 0)-(if old₁=old₂ then 1 else 0) else 0

def edgeSplitNumerator (anchor e same a b c d : Bool):ℤ:=
  if anchor && e then (if (a && d) || (b && c) then 0 else 1)-(if same then 2 else 0) else 0

variable {I : Type} [Fintype I] [DecidableEq I]

theorem deterministic_integer_prices (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (sy : symm (matrixOf E)) (ir : Irreflexive E) (minCut : ∀ U,insideCost (matrixOf E) w S≤ insideCost (matrixOf E) w U)
    (mode : ColourMove) (mark : V (Fin 4→I)) (non : ∀ u,0≤mark u):
    let small (j:I):=decide (j∈S)
    let col (u : Fin 4→I) (j:I):=recolour mode (small j) (decide (E (u 0) j)) (decide (E (u 1) j))
    0≤average (sample w 6) (fun u=>
      let v:=dropSite (dropSite u)
      if needsEdge mode && !decide (E (v 0) (v 1)) then 0 else
        mark v*((deltaNumerator (decide (E (u 4) (u 5))) (small (u 4)) (small (u 5))
          (col v (u 4)) (col v (u 5)):ℤ):ℝ)/2):=by
  intro small col
  let U (v : Fin 4→I):=univ.filter (fun j=>col v j=true)
  let m (v : Fin 4→I):=if needsEdge mode && !decide (E (v 0) (v 1)) then 0 else mark v
  have pos (v : Fin 4→I) : 0≤m v:=by unfold m;split <;> first | exact le_rfl | exact non v
  have old (i j:I) : halfEdge E S i j = (if decide (E i j) && (small i==small j) then (1/2:ℝ) else 0):=by
    by_cases edge:E i j <;> by_cases a:i∈S <;> by_cases b:j∈S <;> simp [halfEdge,small,edge,a,b]
  have modified (v : Fin 4→I) (i j:I):halfEdge E (U v) i j =
      (if decide (E i j) && (col v i==col v j) then (1/2:ℝ) else 0):=by
    cases a:col v i <;> cases b:col v j <;> by_cases edge:E i j <;> simp [halfEdge,U,edge,a,b]
  have entry (e a b c d : Bool): ((deltaNumerator e a b c d:ℤ):ℝ)/2=
      (if e && (c==d) then (1/2:ℝ) else 0)-(if e && (a==b) then (1/2:ℝ) else 0):=by
    cases e <;> cases a <;> cases b <;> cases c <;> cases d <;> norm_num [deltaNumerator]
  have pay:=deterministic_flags E S w hw sy ir minCut U m pos
  convert pay using 2
  funext u
  dsimp only
  rw [modified,old]
  unfold m
  split <;> simp_all only [zero_mul,←entry,mul_div_assoc]

theorem split_integer_price (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : PathStructure.TriangleFree E) (S : Finset I) (w : V I) (hw : capacities w)
    (minCut : ∀ U,insideCost (matrixOf E) w S≤ insideCost (matrixOf E) w U)
    (mark : V (Fin 4→I)) (non : ∀ u,0≤mark u):
    0≤average (sample w 6) (fun u=>mark (dropSite (dropSite u))*
      ((edgeSplitNumerator (decide (E (u 0) (u 1))) (decide (E (u 4) (u 5))) (decide (u 4∈S ↔ u 5∈S))
       (decide (E (u 0) (u 4))) (decide (E (u 1) (u 4))) (decide (E (u 0) (u 5))) (decide (E (u 1) (u 5))):ℤ):ℝ)/4):=by
  have pay:=edge_split_flags E sy ir tf S w hw minCut mark non
  convert pay using 2
  funext u
  dsimp only
  by_cases anchor:E (u 0) (u 1)
  · simp only [anchor,if_true,decide_true,edgeSplitNumerator,Bool.true_and]
    by_cases edge:E (u 4) (u 5) <;> by_cases same:(u 4∈S ↔ u 5∈S) <;>
      by_cases cross:(E (u 0) (u 4) ∧ E (u 1) (u 5)) ∨ (E (u 1) (u 4) ∧ E (u 0) (u 5)) <;>
      simp [edge,same,cross,halfEdge] <;> ring
  · simp [anchor,edgeSplitNumerator]

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.deterministic_integer_prices
#print axioms SparseHalfSuite.ColoredCuts.split_integer_price
