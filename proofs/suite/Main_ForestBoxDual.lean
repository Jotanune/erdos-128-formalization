import Main_ForestDualRead
import Main_ReducedPrices
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem forest_alpha_endpoint {T : ℝ} (floor : 4899/200000≤T) :
    cutEnvelope (3673/10000)<T := by
  calc cutEnvelope (3673/10000)=(4897787/200000000:ℝ) := by norm_num [cutEnvelope,Completion.lowerEnvelope]
       _<4899/200000 := by norm_num
       _≤T := floor

/-- Two potentially different dual rows are evaluated at the same physical
cut with the same upper price endpoint. Their conclusions are precisely
the residual and the degree-weighted absolute bias of that cut. -/
theorem two_forest_observables (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (S : Finset I)
    (minimum : ∀ U,insideCost (matrixOf E) w S ≤ insideCost (matrixOf E) w U)
    {x y T cap : ℝ} (xp : 0<x) (yp : 1/2<y)
    (mx : ∑ i,shore w S i=x) (my : ∑ i,shore w Sᶜ i=y) (total : x+y=1)
    (floor : 4899/200000≤T) (capOK : insideCost (matrixOf E) w S≤cap) (bad : T≤beta (matrixOf E) w)
    (z₁ z₂ : ForestRow) (U₁ U₂ : ℝ) :
    let A := matrixOf E
    let X := shore w S
    let ν i := shore w Sᶜ i/y
    let p := 1/(2*y)
    let q := 1-p
    let k := 4*T
    let d := row A ν
    let W i := row A X i/x
    let r := average ν d
    let L := average ν W
    let μ := energy A ν
    let s := (μ-k*p^2)/q
    let h := x/y
    let t := ((T-cap+energy A (shore w Sᶜ))/y^2)/q
    let C := (h*L+μ-t-k*p^2)/p
    let αy := (3673/10000)/y
    z₁.majorant (fun d W=>-(d-r)*(W-L)) r L q k p s h t C αy U₁ →
    z₂.majorant (fun d W=>d*|2*W-1|) r L q k p s h t C αy U₂ →
    average ν (fun i=>d i*(1/2-W i))≤r*(1/2-L)+U₁+z₁.B*(r*(s-r))+z₁.K*μ ∧
    average ν (fun i=>d i*|2*W i-1|)≤U₂+z₂.B*(r*(s-r))+z₂.K*μ := by
  intro A X ν p q k d W r L μ s h t C αy zJ zB
  have tr := Deletion.matrix_triangle E sy ir tf
  have y0 : 0<y := by linarith
  have q0 : 0<q := by dsimp [q,p];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  have law : capacities ν := ⟨fun i=>div_nonneg (shore_nonneg hw _ i) y0.le,by
    simp only [ν,div_eq_mul_inv,←sum_mul,my,mul_inv_cancel₀ y0.ne']⟩
  have restore : (fun i=>X i+y*ν i)=w := by
    have eq : (fun i=>X i+y*ν i)=(fun i=>X i+shore w Sᶜ i) := by funext i;dsimp [ν];field_simp
    rw [eq];exact shore_decomposition w S
  have price : t≤((T-energy A X)/y^2)/q := by
    apply div_le_div_of_nonneg_right _ q0.le
    apply div_le_div_of_nonneg_right _ (sq_nonneg y)
    change energy A X+energy A (shore w Sᶜ)≤cap at capOK
    linarith only [capOK]
  have dom := forest_site_domain sy ir tf hw S minimum xp y0 mx
    (by linarith only [floor] : 0<T) (by norm_num : (1:ℝ)/3≤3673/10000) (forest_alpha_endpoint floor) bad
  have box i (hi : 0<ν i) :
      0≤W i ∧ W i≤1 ∧ 0≤d i ∧ d i≤h*W i ∧ d i+h*W i≤αy ∧ d i≤αy/2 := by
    obtain ⟨w0,w1,d0,flip,both,half⟩:=dom i hi
    refine ⟨w0,w1,d0,flip,both.le,half.le.trans_eq ?_⟩;dsimp only [αy];ring
  have J := priced_cell_majorant A tr X ν (shore_nonneg hw _) law xp yp mx total (restore ▸ bad) price z₁ _ U₁ box zJ
  have B := priced_cell_majorant A tr X ν (shore_nonneg hw _) law xp yp mx total (restore ▸ bad) price z₂ _ U₂ box zB
  refine ⟨?_,B⟩
  rw [centered_residual_identity ν d W law]
  change average ν (fun i=>-(d i-r)*(W i-L))≤U₁+z₁.B*(r*(s-r))+z₁.K*μ at J
  change r*(1/2-L)+average ν (fun i=>-(d i-r)*(W i-L))≤_
  linarith only [J]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.forest_alpha_endpoint
#print axioms SparseHalfSuite.Cuts.two_forest_observables
