import Main_HighPrice
import Main_PriceMoment
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

def average (ν : V I) : V I→ₗ[ℝ]ℝ where
  toFun f := ∑ i,ν i*f i
  map_add' := by intro f g;simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro k f;change ∑ i,ν i*(k*f i)=k*(∑ i,ν i*f i)
    rw [mul_sum];apply sum_congr rfl;intro i _;ring

theorem average_cap (ν : V I) (law : capacities ν) (f : V I) (c : ℝ)
    (bound : ∀ i,0<ν i → f i≤c) : average ν f≤c := by
  have term i : ν i*f i≤ν i*c := by
    rcases (law.1 i).eq_or_lt with z|p
    · simp [←z]
    · exact mul_le_mul_of_nonneg_left (bound i p) p.le
  have h := sum_le_sum (s:=univ) (fun i _=>term i)
  rwa [←sum_mul,law.2,one_mul] at h

/-- Dual polynomial on a cell with two free multipliers and three nonnegative
ones. The interval evaluation only supplies a pointwise upper bound. -/
theorem dual_budget (ν : V I) (law : capacities ν) (d W H paid obs : V I)
    (r L σ μ B K a e N ceiling : ℝ) (B0 : 0≤B) (K0 : 0≤K) (N0 : 0≤N)
    (deg : average ν d=r) (density : average ν W=L)
    (variance : average ν (fun i=>(d i-r)^2)≤r*σ+average ν H)
    (upper : average ν (fun i=>if 1/2<W i then d i else 0)≤μ)
    (slack : 0≤average ν paid)
    (cells : ∀ i,0<ν i → obs i+a*(d i-r)+e*(W i-L)+B*(H i-(d i-r)^2)
      -K*(if 1/2<W i then d i else 0)+N*paid i≤ceiling) :
    average ν obs≤ceiling+B*(r*σ)+K*μ := by
  let v i := d i-r
  let w i := W i-L
  let hi i := if 1/2<W i then d i else 0
  let sqr i := (d i-r)^2
  have centered (f : V I) (m : ℝ) (mean : average ν f=m) : average ν (fun i=>f i-m)=0 := by
    change (∑ i,ν i*(f i-m))=0
    simp only [mul_sub,sum_sub_distrib,←sum_mul,law.2,one_mul]
    exact sub_eq_zero.mpr mean
  have v0 : average ν v=0 := centered d r deg
  have w0 : average ν w=0 := centered W L density
  let F : V I := obs+a • v+e • w+B • (H-sqr)-K • hi+N • paid
  have bound : average ν F≤ceiling := average_cap ν law F ceiling cells
  dsimp only [F] at bound
  simp only [map_add,map_sub,map_smul,smul_eq_mul,v0,w0,mul_zero,add_zero] at bound
  have cv := mul_le_mul_of_nonneg_left variance B0
  have ku := mul_le_mul_of_nonneg_left upper K0
  have np := mul_nonneg N0 slack
  change B*average ν sqr≤B*(r*σ+average ν H) at cv
  change K*average ν hi≤K*μ at ku
  linarith only [bound,cv,ku,np]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.average_cap
#print axioms SparseHalfSuite.Cuts.dual_budget
