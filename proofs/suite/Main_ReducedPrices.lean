import Main_ForestPriceCap
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- Lower the physical price towards the degree until the prescribed average is reached.
Zero-mass sites can be kept at the degree. No sitewise division by the degree is used. -/
theorem reduced_price_exists (ν d c₀ : V I) (law : capacities ν) {ceiling reserve : ℝ}
    (ordered : ∀ i,0<ν i → d i≤c₀ i) (space : average ν d≤ceiling)
    (allowance : average ν c₀-ceiling≤reserve) (paid : 0≤reserve) :
    ∃ c : V I, (∀ i,0<ν i → d i≤c i ∧ c i≤c₀ i) ∧ average ν c≤ceiling ∧
      average ν (fun i=>c₀ i-c i)≤reserve := by
  by_cases done : average ν c₀≤ceiling
  · exact ⟨c₀,fun i pos=>⟨ordered i pos,le_rfl⟩,done,by simpa only [sub_self,avg_constant ν law] using (show 0≤reserve from paid)⟩
  let a := average ν d
  let b := average ν c₀
  have pos : 0<b-a := by change a≤ceiling at space;change ¬b≤ceiling at done;linarith
  let t := (b-ceiling)/(b-a)
  have t0 : 0≤t := div_nonneg (by change ¬b≤ceiling at done;linarith) pos.le
  have t1 : t≤1 := (div_le_one pos).mpr (by change a≤ceiling at space;linarith)
  have tq : t*(b-a)=b-ceiling := div_mul_cancel₀ _ pos.ne'
  let c i := (1-t)*c₀ i+t*d i
  have mean : average ν c=ceiling := by
    change (∑ i,ν i*((1-t)*c₀ i+t*d i))=ceiling
    have e i : ν i*((1-t)*c₀ i+t*d i)=(1-t)*(ν i*c₀ i)+t*(ν i*d i) := by ring
    simp only [e,sum_add_distrib,←mul_sum]
    change (1-t)*b+t*a=ceiling;nlinarith only [tq]
  refine ⟨c,?_,mean.le,?_⟩
  · intro i hi
    have gap := sub_nonneg.mpr (ordered i hi)
    have h := mul_nonneg (sub_nonneg.mpr t1) gap
    have k := mul_nonneg t0 gap
    dsimp [c];exact ⟨by linarith only [h],by linarith only [k]⟩
  · change average ν (c₀-c)≤_
    rw [map_sub,mean];exact allowance

/-- Every mixed purchase loses at most the single reserve in the mean price. -/
theorem reduced_purchase (ν c₀ c g : V I) (law : capacities ν)
    (box : ∀ i,0≤g i ∧ g i≤ν i) (ordered : ∀ i,0<ν i → c i≤c₀ i)
    {reserve old cost : ℝ} (loss : average ν (fun i=>c₀ i-c i)≤reserve)
    (purchase : old≤cost+∑ i,g i*c₀ i) :
    old-reserve≤cost+∑ i,g i*c i := by
  have bound i : g i*c₀ i-g i*c i≤ν i*(c₀ i-c i) := by
    rcases (law.1 i).eq_or_lt with z|p
    · have h : g i=0 := by linarith only [(box i).1,(box i).2,z]
      simp [h,←z]
    · rw [←mul_sub];exact mul_le_mul_of_nonneg_right (box i).2 (sub_nonneg.mpr (ordered i p))
  have sum := sum_le_sum (s:=univ) (fun i _=>bound i)
  rw [sum_sub_distrib] at sum
  change _≤average ν (fun i=>c₀ i-c i) at sum
  linarith only [purchase,sum,loss]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.reduced_price_exists
#print axioms SparseHalfSuite.Cuts.reduced_purchase
