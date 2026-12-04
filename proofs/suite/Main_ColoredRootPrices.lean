import Main_ColoredRootFields
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def anchorAt (E : I→I→Prop) [DecidableRel E] (S : Finset I) (side other edge : Bool) (i j : I):ℝ :=
  if decide (i∈S)=side ∧ decide (j∈S)=other ∧ decide (E i j)=edge then 1 else 0

def crossingAt (A : M I) (S : Finset I) (side : Bool) (i j : I):ℝ :=
  if decide (j∈S)=(!side) then A i j else 0

theorem crossing_mean (A : M I) (w : V I) (S : Finset I) (side : Bool) (i : I) (matchSide : decide (i∈S)=side) :
    average w (crossingAt A S side i)=row A (shore w (if i∈S then Sᶜ else S)) i := by
  change (∑ j,w j*crossingAt A S side i j)=∑ j,A i j*_
  apply sum_congr rfl;intro j _
  by_cases a : i∈S <;> by_cases b : j∈S <;> simp_all [crossingAt,shore,mul_comm]

theorem root_observables (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (sy : Symmetric E) (ir : Irreflexive E) (hm : ∀ p,capacities p → beta (matrixOf E) p≤beta (matrixOf E) w)
    (positive : ∀ i,0<w i) (minimal : ∀ U,insideCost (matrixOf E) w S ≤ insideCost (matrixOf E) w U)
    {T cap : ℝ} (bad : T≤beta (matrixOf E) w) (upper : ∀ i,row (matrixOf E) w i≤cap)
    (side other edge : Bool) :
    let obs (u : Fin 6→I):=observation E S u
    0≤average (sample w 6) (fun u=>rootFloor side other edge T (obs u)) ∧
    0≤average (sample w 6) (fun u=>rootCross side other edge T (obs u)) ∧
    0≤average (sample w 6) (fun u=>rootWindow side other edge cap T (obs u)) := by
  intro o
  let A:=matrixOf E
  let a:=anchorAt E S side other edge
  let cr:=crossingAt A S side
  have same i j : bit (decide (E i j))=A i j := by by_cases h : E i j <;> simp [A,bit,matrixOf,h]
  have an i j : 0≤a i j := by dsimp [a,anchorAt];split <;> norm_num
  have sideProof i (h : ∃ j,0<a i j) : decide (i∈S)=side := by
    obtain ⟨j,h⟩:=h;dsimp [a,anchorAt] at h;split at h
    · next yes=>exact yes.1
    · linarith
  have deg i : average w (A i)=row A w i := by change (∑ j,w j*A i j)=∑ j,A i j*w j;exact sum_congr rfl fun j _=>mul_comm _ _
  have sub (f : V I) (k : ℝ) : average w (fun i=>f i-k)=average w f-k := by
    change average w (f-(fun _=>k))=_;rw [map_sub,avg_constant w hw]
  have rev (f : V I) (k : ℝ) : average w (fun i=>k-f i)=k-average w f := by
    change average w ((fun _=>k)-f)=_;rw [map_sub,avg_constant w hw]
  have prices i:=root_side_prices E S w hw sy ir hm positive minimal bad i
  have first i : 0≤average w (fun j=>A i j-4*T) := by rw [sub,deg];exact sub_nonneg.mpr (prices i).1
  have second i (h : ∃ j,0<a i j) : 0≤average w (fun j=>cr i j-2*T) := by
    rw [sub,crossing_mean _ _ _ _ _ (sideProof i h)];exact sub_nonneg.mpr (prices i).2
  have third i : 0≤average w (fun j=>cap-A i j) := by rw [rev,deg];exact sub_nonneg.mpr (upper i)
  have one : 0≤average w (fun _=> (1:ℝ)) := by rw [avg_constant w hw];norm_num
  have p := integrated_root_factors w hw a (fun i j=>A i j-4*T) (fun _ _=>1) an (fun i _=>⟨first i,one⟩)
  have q := integrated_root_factors w hw a (fun i j=>cr i j-2*T) (fun _ _=>1) an (fun i h=>⟨second i h,one⟩)
  have r := integrated_root_factors w hw a (fun i j=>cap-A i j) (fun i j=>A i j-4*T) an (fun i _=>⟨third i,first i⟩)
  dsimp only [rootFloor,rootWindow,rootCross,rootAnchor,observation,o]
  simp_rw [same]
  exact ⟨by simpa only [mul_one] using p,by simpa only [mul_one] using q,r⟩

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.crossing_mean
#print axioms SparseHalfSuite.ColoredCuts.root_observables
