import ArcPeriod
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Arc
open Minimum PathStructure DegreeReduction Vega Cuts Regular
noncomputable section
set_option maxHeartbeats 1500000
variable {n k : ℕ}

def partialSum (g : ℕ→ℝ) (i : ℕ):=∑ j∈range i,g j

theorem balanced_start (positive : 0<n) (g : ℕ→ℝ) (periodic : ∀ i,g (i+n)=g i)
    (credit : 0≤partialSum g n) :
    ∃ a<n,∀ r≤n,0≤∑ j∈Ico a (a+r),g j:=by
  obtain ⟨a,ha,low⟩:=exists_min_image (range n) (partialSum g)
    ⟨0,mem_range.mpr positive⟩
  have ha':=mem_range.mp ha
  refine ⟨a,ha',?_⟩
  intro r hr
  rw [sum_Ico_eq_sub g (by omega : a≤a+r)]
  apply sub_nonneg.mpr
  by_cases first : a+r<n
  · exact low _ (mem_range.mpr first)
  · let d:=a+r-n
    have dlt : d<n:=by dsimp [d];omega
    have dmin:=low _ (mem_range.mpr dlt)
    have Eq : partialSum g (a+r)=partialSum g n+partialSum g d:=by
      have u : a+r=n+d:=by dsimp [d];omega
      rw [u,partialSum,sum_range_add]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [Nat.add_comm n i,periodic]
    change partialSum g a≤partialSum g (a+r)
    linarith only [credit,dmin,Eq]

namespace Circle
variable (c : Circle n k)

theorem start (floor : (n:ℝ)*(3*n/10+1/2)<∑ i∈range n,c.length i) :
    ∃ (a:ℕ),a<n ∧ ∃ q:ℝ,3*n/10+1/2<q ∧
       ∀ d≤n,(d:ℝ)*q ≤∑ j∈Ico a (a+d),c.length j:=by
  let q:=(∑ i∈range n,c.length i)/(n:ℝ)
  let g (i):=c.length i-q
  have hn : (0:ℝ)<n:=by exact_mod_cast c.npos
  have best : 3*(n:ℝ)/10+1/2<q:=(lt_div_iff₀ hn).mpr (by linarith only [floor])
  have zero : partialSum g n=0:=by
    simp only [partialSum,g,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,q]
    rw [mul_div_cancel₀ _ hn.ne',sub_self]
  obtain ⟨a,ha,eq⟩:=balanced_start c.npos g (fun i=>by rw [show g (i+n)=c.length (i+n)-q from rfl,c.periodic]) zero.ge
  refine ⟨a,ha,q,best,?_⟩
  intro d hd
  have h:=eq d hd
  simp only [g,sum_sub_distrib,sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul] at h
  exact sub_nonneg.mp h
end Circle

end
end SparseHalfSuite.Graphon.Third.Arc
#print axioms SparseHalfSuite.Graphon.Third.Arc.balanced_start
#print axioms SparseHalfSuite.Graphon.Third.Arc.Circle.start
