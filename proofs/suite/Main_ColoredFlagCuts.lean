import Main_ColoredRootCut
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def halfEdge (E : I→I→Prop) [DecidableRel E] (S : Finset I) (i j : I):ℝ:=
  if E i j ∧ (i∈S ↔ j∈S) then 1/2 else 0

theorem old_colour (E : I→I→Prop) [DecidableRel E] (S : Finset I) (i j : I) :
    diagPrice (matrixOf E) S (i,j)+diagPrice (matrixOf E) Sᶜ (i,j)=halfEdge E S i j:=by
  by_cases e:E i j <;> by_cases a:i∈S <;> by_cases b:j∈S <;> norm_num [diagPrice,pairSame,halfEdge,memberPay,matrixOf,e,a,b]

/-- Every new deterministic bipartition, including one prescribed by the
colours and adjacencies of the roots, pays at least the original minimum. -/
theorem deterministic_flags (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (sy : symm (matrixOf E)) (ir : Irreflexive E) (minCut : ∀ U,insideCost (matrixOf E) w S ≤ insideCost (matrixOf E) w U)
    (U : (Fin 4→I)→Finset I) (mark : V (Fin 4→I)) (non : ∀ u,0≤mark u) :
    0≤average (sample w 6) (fun u=>mark (dropSite (dropSite u))*
      (halfEdge E (U (dropSite (dropSite u))) (u 4) (u 5)-halfEdge E S (u 4) (u 5))) := by
  let A:=matrixOf E
  have diag (i : I) : A i i=0:=by simp [A,matrixOf,ir i]
  have ok u i : 0≤memberPay (U u) i ∧ memberPay (U u) i≤1:=by unfold memberPay;split <;> norm_num
  have pay:=flagged_cut_row A sy diag w hw S minCut mark non (fun u=>memberPay (U u)) ok
  have eq (u : Fin 4→I) (i j : I) : fracPrice A (memberPay (U u)) (i,j)-diagPrice A S (i,j)-diagPrice A Sᶜ (i,j)=
      halfEdge E (U u) i j-halfEdge E S i j:=by
    rw [sub_sub,old_colour,ordinary_colour_cost];rfl
  change 0≤average (sample w 6) (fun u=>mark (dropSite (dropSite u))*
    (fracPrice A (memberPay (U (dropSite (dropSite u)))) (u 4,u 5)-diagPrice A S (u 4,u 5)-diagPrice A Sᶜ (u 4,u 5))) at pay
  simpa only [eq] using pay

theorem edge_split_flags (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : PathStructure.TriangleFree E) (S : Finset I) (w : V I) (hw : capacities w)
    (minCut : ∀ U,insideCost (matrixOf E) w S ≤ insideCost (matrixOf E) w U)
    (mark : V (Fin 4→I)) (non : ∀ u,0≤mark u) :
    let alt a b i j : ℝ:=if E i j ∧ ¬((E a i ∧ E b j) ∨ (E b i ∧ E a j)) then 1/4 else 0
    0≤average (sample w 6) (fun u=>if E (u 0) (u 1) then mark (dropSite (dropSite u))*
       (alt (u 0) (u 1) (u 4) (u 5)-halfEdge E S (u 4) (u 5)) else 0) := by
  intro alt
  let A:=matrixOf E
  let m (u : Fin 4→I):=if E (u 0) (u 1) then mark u else 0
  let f (u : Fin 4→I):=edgeColour E (u 0) (u 1)
  have ok u i : 0≤f u i ∧ f u i≤1:=by unfold f edgeColour;split_ifs <;> norm_num
  have pay:=flagged_cut_row A (Deletion.matrix_triangle E sy ir tf).symmetry (fun i=>by simp [A,matrixOf,ir i])
    w hw S minCut m (fun u=>by dsimp only [m];split <;> first | exact non u | exact le_rfl) f ok
  change 0≤average (sample w 6) (fun u=>m (dropSite (dropSite u))*(fracPrice A (f (dropSite (dropSite u))) (u 4,u 5)-
    diagPrice A S (u 4,u 5)-diagPrice A Sᶜ (u 4,u 5))) at pay
  convert pay using 2
  funext u
  have h0 : dropSite (dropSite u) (0:Fin 4)=u 0:=rfl
  have h1 : dropSite (dropSite u) (1:Fin 4)=u 1:=rfl
  by_cases hit:E (u 0) (u 1)
  · simp only [m,f,h0,h1,if_pos hit,sub_sub]
    rw [old_colour,edge_colour_cost E sy tf _ _ _ _ hit]
  · simp only [m,h0,h1,if_neg hit,zero_mul]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.old_colour
#print axioms SparseHalfSuite.ColoredCuts.deterministic_flags
#print axioms SparseHalfSuite.ColoredCuts.edge_split_flags
