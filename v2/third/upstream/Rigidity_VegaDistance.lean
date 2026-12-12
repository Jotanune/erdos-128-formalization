import Rigidity_VegaPaired
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Vega
noncomputable section
variable {K : Type} [Fintype K]

omit [Fintype K] in
theorem matrix_simple (A : M K) (sy : symm A) (range : ∀ i j,A i j∈Set.Icc 0 1) (zone : K→Fin 3) :
    symm (matrix A zone) ∧ ∀ i j,matrix A zone i j∈Set.Icc 0 1 := by
  constructor
  · rintro (a|a|a|a) (b|b|b|b) <;> dsimp only [matrix] <;> first | exact sy _ _ | rfl | simp [eq_comm]
  · rintro (a|a|a|a) (b|b|b|b) <;> dsimp only [matrix] <;> first | exact range _ _ | (split <;> norm_num) | norm_num

theorem profile_dist (u f : V K) (P Q H : Fin 3→ℝ) {x y : ℝ} (xn : 0≤x) (yn : 0≤y) :
    (∑ i,|profile u P Q x y i-profile f H H 0 0 i|)=(∑ i,|u i-f i|)+(∑ i,|P i-H i|)+(∑ i,|Q i-H i|)+x+y := by
  simp [profile,Fintype.sum_sum_type,Fin.sum_univ_two,abs_of_nonneg xn,abs_of_nonneg yn];ring

theorem near_paired_profile (A : M K) (zone : K→Fin 3) (pure : ∀ i j,zone i=zone j → A i j=0)
    (u : V K) (P Q : Fin 3→ℝ) (x y ε : ℝ) (law : capacities (profile u P Q x y)) (en : 0≤ε)
    (loP : ∀ i,1/3-ε≤row (matrix A zone) (profile u P Q x y) (.inr (.inl i)))
    (loQ : ∀ i,1/3-ε≤row (matrix A zone) (profile u P Q x y) (.inr (.inr (.inl i))))
    (lowX : 1/3-ε≤row (matrix A zone) (profile u P Q x y) (.inr (.inr (.inr 0))))
    (sparse : ∀ v,capacities v → beta A v≤1/50) :
    ∃ v : V (Sites K), capacities v ∧ beta (matrix A zone) v≤81/4175 ∧
        (∑ i,|profile u P Q x y i-v i|)≤8*(x+y)+38*ε := by
  classical
  let R:=zonal zone u
  let C:=∑ i,u i
  have xn : 0≤x := law.1 (.inr (.inr (.inr 0)))
  have yn : 0≤y := law.1 (.inr (.inr (.inr 1)))
  have un i : 0≤u i := law.1 (.inl i)
  have rn i : 0≤R i := sum_nonneg fun k _=>by by_cases same : zone k=i <;> simp [same,un]
  have sum : (∑ j,R j)=C := zone_mass zone u
  have total:=law.2;rw [profile_mass,←zone_mass zone u] at total
  have lowp i := (loP i).trans_eq (row_outer A zone u P Q x y i).1
  have lowq i := (loQ i).trans_eq (row_outer A zone u P Q x y i).2
  have lowx := lowX.trans_eq (row_centres A zone u P Q x y).1
  have outer:=outer_projection P Q R x y ε xn yn en total lowp lowq
  have ceil:=core_ceiling P Q R x y ε yn total lowp lowx
  dsimp only at outer;rw [sum] at outer ceil
  obtain ⟨a,an,au,small,hn,gap⟩:=repaired_distance P Q R rn x y ε (add_nonneg xn yn) en C sum ceil outer
  let f i:=a*u i
  let H i:=a*R i+(1-3*(a*C))/6
  have fmass : (∑ i,f i)=a*C := by dsimp [f,C];rw [←mul_sum]
  have fzone i : zonal zone f i=a*R i := by
    dsimp [f,R,zonal];rw [mul_sum];apply sum_congr rfl;intro j _
    by_cases same : zone j=i <;> simp [same]
  have Hmass : (∑ i,H i)=a*C+3*((1-3*(a*C))/6) := by
    dsimp [H];rw [sum_add_distrib,←mul_sum,sum];simp
  have zeros i : 0≤f i := mul_nonneg an (un i)
  have hcase:=paired_frame A zone pure f zeros (fmass ▸ small) (normalized_core_hand A f zeros sparse)
  dsimp only at hcase;simp_rw [fzone,fmass] at hcase
  refine ⟨profile f H H 0 0,profile_capacity zeros hn hn (by norm_num) (by norm_num) (by rw [fmass,Hmass];ring),hcase,?_⟩
  have cd : (∑ i,|u i-f i|)=(1-a)*C := by
    dsimp only [C];rw [mul_sum];apply sum_congr rfl;intro j _
    rw [abs_of_nonneg (sub_nonneg.mpr (by simpa only [f,one_mul] using mul_le_mul_of_nonneg_right au (un j)))]
    dsimp only [f];ring
  rw [profile_dist _ _ _ _ _ xn yn,cd];change _≤8*(x+y)+38*ε
  dsimp only at gap;linarith only [gap]
end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.matrix_simple
#print axioms SparseHalfSuite.Graphon.Vega.profile_dist
#print axioms SparseHalfSuite.Graphon.Vega.near_paired_profile
