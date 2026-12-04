import Rigidity_VegaRegularizer
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Vega
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Zero-padded deleted types carry neither capacity nor regulator. The high
and low degree guards are imposed only where the regulator is positive. -/
theorem active_budget (A : M I) (sy : symm A) (w Ω : V I) (hw : capacities w) (positive : ∀ i,0≤Ω i)
    (S : Finset I) (six : S.card=6) {k L z ε : ℝ} (lp : 0<L)
    (total : ∑ i,Ω i=3*k-1) (flat : ∀ i,0<w i → row A Ω i=k) (ex : ∀ i∈S,L≤Ω i)
    (low : ∀ i,0<Ω i → 1/3-ε≤row A w i) (hi : ∀ i,0<Ω i → row A w i≤1/3+ε)
    (centres : (∑ i∈S,(row A w i-1/3))=z) :
    L*(z+6*ε)≤1/3+ε*(3*k-1) ∧ k≤(1/3+ε)*(3*k-1) := by
  let t (i : I):=row A w i-1/3
  have bil : form A Ω w=k := by
    rw [form_symm sy];unfold form
    have eq (i : I) : w i*row A Ω i=w i*k := by
      rcases (hw.1 i).eq_or_lt with h|h
      · simp [←h]
      · rw [flat i h]
    simp_rw [eq];rw [←sum_mul,hw.2,one_mul]
  have pay : (∑ i,Ω i*t i)=1/3 := by
    dsimp [t];simp_rw [mul_sub];rw [sum_sub_distrib,←sum_mul,total]
    change form A Ω w-_=1/3;rw [bil];ring
  have full : (∑ i,Ω i*(t i+ε))=1/3+ε*(3*k-1) := by
    simp_rw [mul_add];rw [sum_add_distrib,pay,←sum_mul,total];ring
  have nn i (p : 0<Ω i) : 0≤t i+ε := by dsimp [t];linarith only [low i p]
  have prod i : 0≤Ω i*(t i+ε) := by
    rcases (positive i).eq_or_lt with h|h
    · simp [←h]
    · exact mul_nonneg h.le (nn i h)
  have part := Finset.sum_le_sum (s:=S) (fun i h=>mul_le_mul_of_nonneg_right (ex i h) (nn i (lp.trans_le (ex i h))))
  have all := Finset.sum_le_univ_sum_of_nonneg (s:=S) prod
  have marked : (∑ i∈S,L*(t i+ε))=L*(z+6*ε) := by
    rw [←mul_sum,sum_add_distrib];change L*((∑ i∈S,(row A w i-1/3))+_)=_
    rw [centres,sum_const,six];simp [nsmul_eq_mul]
  have up i : Ω i*row A w i≤Ω i*(1/3+ε) := by
    rcases (positive i).eq_or_lt with h|h
    · simp [←h]
    · exact mul_le_mul_of_nonneg_left (hi i h) h.le
  have upper := sum_le_sum (s:=univ) (fun i _=>up i)
  change form A Ω w≤_ at upper
  rw [←sum_mul,total,bil] at upper
  exact ⟨marked ▸ full ▸ part.trans all,by linarith only [upper]⟩
end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.active_budget
