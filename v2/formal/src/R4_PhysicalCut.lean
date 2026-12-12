import R4_DensityRounding
import R4_Graph
open R3Spectral Finset
namespace R4Rounding
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def cost (A : M ι) (x : V ι) := form A x x/2
theorem splitCost (A : M ι) (hs : symm A) (s t : V ι) (k l : ℝ) :
    cost A (fun i=>k*s i+l*t i)= k^2*cost A s+l^2*cost A t+k*l*form A s t := by
  unfold cost
  rw [form_add_left,form_add_right,form_add_right,form_symm hs t s]
  ring

/-- s and t are the two shores of one cut in mass coordinates. The proof
even permits splitting a site's mass between them. -/
theorem physicalCut (A : M ι) (hs : symm A) (s t : V ι) (m : ℝ)
    (s0 : ∀ i,0≤s i) (t0 : ∀ i,0≤t i) (m0 : 0≤m)
    (sm : ∑ i,s i=(1+m)/2) (tm : ∑ i,t i=(1-m)/2) :
    ∃ f : V ι,(∑ i,f i)=1/2 ∧ (∀ i,0≤f i ∧ f i≤s i+t i) ∧
      2*cost A f*(1+m)^2≤(cost A s+cost A t)+m*cost A (fun i=>s i+t i) := by
  let k:=(1+m)⁻¹
  have pos : 0<1+m:=by linarith
  have k0 : 0≤k:=inv_nonneg.mpr pos.le
  have k1 : k≤1:=inv_le_one_of_one_le₀ (by linarith)
  have kt : k*(1+m)=1:=inv_mul_cancel₀ pos.ne'
  have all := splitCost A hs s t 1 1
  simp only [one_mul,one_pow,mul_one] at all
  rw [all]
  by_cases first : 2*cost A s≤cost A s+cost A t+m*(cost A s+cost A t+form A s t)
  · refine ⟨fun i=>k*s i,?_,?_,?_⟩
    · rw [←Finset.mul_sum,sm];linarith only [kt]
    · intro i
      exact ⟨mul_nonneg k0 (s0 i),(mul_le_of_le_one_left (s0 i) k1).trans (le_add_of_nonneg_right (t0 i))⟩
    · have h:=splitCost A hs s t k 0
      simp only [zero_mul,add_zero,zero_pow (by decide : 2≠0),mul_zero] at h
      rw [h]
      have id : k^2*(1+m)^2=1:=by rw [←mul_pow,kt,one_pow]
      linarith only [first,congrArg (fun u : ℝ=>2*cost A s*u) id]
  · refine ⟨fun i=>(1-k)*s i+1*t i,?_,?_,?_⟩
    · rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sm,tm];linarith only [kt]
    · intro i
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr k1) (s0 i)) (by simpa using t0 i)
      · simp only [one_mul];exact add_le_add_right (mul_le_of_le_one_left (s0 i) (by linarith)) _
    · rw [splitCost A hs]
      have km : (1-k)*(1+m)=m:=by linarith only [kt]
      have kk : (1-k)^2*(1+m)^2=m^2:=by rw [←mul_pow,km]
      have ax : 0≤(1+2*m)*(2*cost A s-(cost A s+cost A t+m*(cost A s+cost A t+form A s t))) :=
        mul_nonneg (by linarith) (by linarith)
      have cross := congrArg (fun z : ℝ=>2*form A s t*(1+m)*z) km
      have ss := congrArg (fun z : ℝ=>2*cost A s*z) kk
      linarith only [ax,cross,ss]
theorem usingBCLCut (A : M ι) (hs : symm A) (s t : V ι) (m : ℝ)
    (s0 : ∀ i,0≤s i) (t0 : ∀ i,0≤t i) (m0 : 0≤m)
    (sm : ∑ i,s i=(1+m)/2) (tm : ∑ i,t i=(1-m)/2)
    (bcl : cost A s+cost A t≤2/47) :
    ∃ f : V ι,(∑ i,f i)=1/2 ∧ (∀ i,0≤f i ∧ f i≤s i+t i) ∧
      (2*cost A (fun i=>s i+t i)≤256/1000 → cost A f<3/125) ∧
      (2*cost A (fun i=>s i+t i)≤266/1000 → cost A f<489/20000) := by
  obtain ⟨f,hf,box,reg⟩:=physicalCut A hs s t m s0 t0 m0 sm tm
  exact ⟨f,hf,box,bclCutRegimes _ _ _ _ m0 bcl (by linarith only [reg])⟩

theorem usingSphereCut (A : M ι) (hs : symm A) (s t : V ι) (m q : ℝ)
    (s0 : ∀ i,0≤s i) (t0 : ∀ i,0≤t i) (m0 : 0≤m)
    (sm : ∑ i,s i=(1+m)/2) (tm : ∑ i,t i=(1-m)/2) (qs : q≤7/100)
    (gw : cost A s+cost A t≤(1-439/500)*cost A (fun i=>s i+t i)+(439/500)*q/2) :
    ∃ f : V ι,(∑ i,f i)=1/2 ∧ (∀ i,0≤f i ∧ f i≤s i+t i) ∧
      (2*cost A (fun i=>s i+t i)≤237/1000 → cost A f<3/125) ∧
      (2*cost A (fun i=>s i+t i)≤245/1000 → cost A f<489/20000) ∧
      (2*cost A (fun i=>s i+t i)≤246/1000 → cost A f<49/2000) := by
  obtain ⟨f,hf,box,reg⟩:=physicalCut A hs s t m s0 t0 m0 sm tm
  exact ⟨f,hf,box,densityRegimes _ _ _ _ _ m0 qs (by linarith only [reg]) gw⟩
#print axioms usingBCLCut
#print axioms usingSphereCut
#print axioms physicalCut
end
end R4Rounding
