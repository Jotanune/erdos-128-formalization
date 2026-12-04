import Main_ColoredSaturatedPlan
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section
variable {I : Type} [Fintype I]

def exhaustedRow (A : M I) (R : V I) (F : I→I→ℝ) (T : ℝ) (z : Fin 6→I):=
  A (z 0) (z 1)*F (z 0) (z 2)*F (z 1) (z 3)/8-T*(R (z 2)*R (z 3))

theorem signed_exhausted_row (A : M I) (w R : V I) (hw : capacities w) (F : I→I→ℝ)
    (f : V I) (half : f∈halves w) {T : ℝ} (bad : T≤beta A w)
    (scaled : ∀ i,w i*average w (F i)=2*average w R*f i) :
    0≤average (sample w 6) (exhaustedRow A R F T) := by
  let π :=productLaw w w
  have first (g : V I) : average π (fun e=>g e.1)=average w g:=by
    rw [product_average];simp_rw [avg_constant w hw]
  let P (i : I) (e : I×I):=F i e.1
  let D (e : I×I):=R e.1
  have exactScale i : w i*average π (P i)=2*average π D*f i:=by simpa only [P,D,first] using scaled i
  have nonneg:=six_physical_bill A w hw P D f half bad exactScale
  let s:=Equiv.swap (3 : Fin 6) 4
  have point (z : Fin 6→I): A (z 0) (z 1)*P (z 0) (z 2,z 3)*P (z 1) (z 4,z 5)/2-
      (2:ℝ)^2*T*(D (z 2,z 3)*D (z 4,z 5))=4*exhaustedRow A R F T (z ∘ s):=by
    change A (z 0) (z 1)*F (z 0) (z 2)*F (z 1) (z 4)/2-2^2*T*(R (z 2)*R (z 4))=
      4*(A (z 0) (z 1)*F (z 0) (z 2)*F (z 1) (z 4)/8-T*(R (z 2)*R (z 4)))
    ring
  simp_rw [point,avg_scale,expectation_permutation] at nonneg;linarith only [nonneg]

theorem saturated_rows (A : M I) (w X U R K : V I) (hw : capacities w) (xn : ∀ i,0≤X i) (un : ∀ i,0≤U i)
    (rn : ∀ i,0≤R i) (unit : ∀ i,X i+U i+R i=1) {u r k T : ℝ} (hu : average w U=u)
    (hr : average w R=r) (hk : average w K=2*k) (quota : average w X+k=1/2)
    (enough : u≤k) (rp : 0<r) (rest : k-u≤r) (bad : T≤beta A w) :
    let F:=exhaustedPay X U R K
    0≤average (sample w 6) (exhaustedRow A R F T) ∧
    0≤average (sample w 6) (exhaustedRow A R (fun i j=>2*R j-F i j) T) := by
  intro F
  let f (i : I):= w i*exhausted X U R k u r i
  have halves:=exhausted_halves w X U R hw xn un rn unit hu hr quota enough rp rest
  have p :=exhausted_mean w X U R K hu hr hk rp
  constructor
  · apply signed_exhausted_row A w R hw F f halves.1 bad
    intro i;rw [(p i).1,hr];dsimp only [f];ring
  · apply signed_exhausted_row A w R hw _ _ halves.2 bad
    intro i;rw [(p i).2,hr];dsimp only [f];ring

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.signed_exhausted_row
#print axioms SparseHalfSuite.ColoredCuts.saturated_rows
