import R3_SphericalTransfer
namespace R3Spectral
open Finset
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι]
def avg (t x : J → ℝ) := ∑ a,t a*x a
theorem variance (t x : J → ℝ) (mass : ∑ a,t a=1) :
    (∑ a,t a*(x a-avg t x)^2)=(∑ a,t a*(x a)^2)-(avg t x)^2 := by
  calc
    _ = ∑ a,((t a*(x a)^2-2*avg t x*(t a*x a))+(avg t x)^2*t a) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,mass]
      change _ - 2*avg t x*avg t x+_ = _
      ring

/-- Adjacency has constant blocks between twin classes. Summing a field on the
clones factors through its conditional average in both slots. Zero masses can
pad classes to the same finite indexing type. -/
theorem cloneAdjacency (A : M ι) (v : V ι) (t x : ι → J → ℝ) :
    (∑ i,∑ j,∑ a,∑ b,(v i*t i a*x i a)*A i j*(v j*t j b*x j b)) =
    form A (fun i=>v i*avg (t i) (x i)) (fun i=>v i*avg (t i) (x i)) := by
  unfold form row avg
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem normSplit (v : V ι) (t x : ι → J → ℝ) (mass : ∀ i, ∑ a,t i a=1) :
    (∑ i,v i*∑ a,t i a*(x i a)^2) =
    (∑ i,v i*(avg (t i) (x i))^2)+(∑ i,v i*∑ a,t i a*(x i a-avg (t i) (x i))^2) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [variance (t i) (x i) (mass i)]
  ring

/-- For a low clone quotient, either the mean field has nonzero norm and a
low quotient, or a single coordinate has small degree. All energies are in
normalized units; var is the nonnegative conditional fluctuation mass. -/
theorem lowComponent (c E N : ℝ) (D var : ι → ℝ) (v0 : ∀ i, 0≤var i)
    (n0 : 0≤N) (vanish : N=0 → E=0) (quota : N+∑ i,var i=1)
    (low : E+∑ i,D i*var i≤c) :
    (∃ i,D i≤c) ∨ (0<N ∧ E≤c*N) := by
  by_cases small : ∃ i,D i≤c
  · exact Or.inl small
  right
  have large (i : ι) : c<D i := lt_of_not_ge (fun h => small ⟨i,h⟩)
  have pay : c*(∑ i,var i) ≤ ∑ i,D i*var i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (large i).le (v0 i)
  have fit : E≤c*N := by nlinarith only [low,pay,congrArg (fun x : ℝ=>c*x) quota]
  refine ⟨lt_of_le_of_ne n0 ?_,fit⟩
  intro zero
  have ez := vanish zero.symm
  have existsPos : ∃ i, 0<var i := by
    by_contra! h
    have H : ∀ i,var i=0 := fun i=>le_antisymm (h i) (v0 i)
    simp [H,←zero] at quota
  obtain ⟨i,hi⟩ := existsPos
  have strict : c*(∑ j,var j)<∑ j,D j*var j := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum (fun j _=>mul_le_mul_of_nonneg_right (large j).le (v0 j))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right (large i) hi⟩
  have s1 : ∑ j,var j = 1 := by linarith
  rw [s1,mul_one] at strict
  linarith only [strict,low,ez]

theorem sevenHundredths (A : M ι) (hs : symm A)
    (ccz : ∀ v ∈ stdSimplex ℝ ι, ∃ z : V ι, (∑ i,v i*(z i)^2)=1 ∧
        form A (fun i=>v i*z i) (fun i=>v i*z i)+(∑ i,v i*row A v i*(z i)^2)≤7/50)
    (w : V ι) (hw : w∈stdSimplex ℝ ι) (pos : ∀ i,0<w i) :
    ∃ X ∈ corr, IsMinOn (gramCost A w) corr X ∧ gramCost A w X≤7/100 := by
  simpa only [show (7/50:ℝ)/2=7/100 by norm_num] using sharpSphere A hs _ ccz w hw pos
#print axioms sevenHundredths
#print axioms lowComponent
end R3Spectral
