import Main_ForestPureMoment
import Main_ForestVariance
import Main_ForestRoots
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- At the same weighted cut, the pure-moment and variance tests refer to a single
probability law on the large shore, including vertices with zero neighborhood mass. -/
theorem shore_moment_guards (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) (S : Finset I)
    {y T : ℝ} (my : (∑ i,shore w Sᶜ i)=y) (large : 1/2<y)
    (t0 : 0≤T) (bad : T≤beta A w) :
    let ν i := shore w Sᶜ i/y
    let j := energy A (shore w Sᶜ)
    let μ := j/y^2
    let r := 2*μ
    let p := 1/(2*y)
    let q := 1-p
    let s := (μ-4*T*p^2)/q
    let σ := s-r
    let d := row A ν
    let n := ∑ i,ν i*max 0 (q-d i)
    let B := max 0 (s-8*T*p)
    capacities ν ∧ 4*T≤μ ∧
      (μ-4*T+(4*T+μ)^2/(1+4*T)<r^2 → 0≤σ) ∧
      0≤n ∧ (∑ i,ν i*(d i-r)^2)≤r*σ+B*n ∧ 4*n^2+(4*(r-q)-B)*n≤r*σ := by
  intro ν j μ r p q s σ d n B
  let X := shore w S
  let Y := shore w Sᶜ
  have yp : 0<y := by linarith
  have law : capacities ν := ⟨fun i=>div_nonneg (shore_nonneg hw _ i) yp.le,by
    simp only [ν,div_eq_mul_inv,←sum_mul,my,mul_inv_cancel₀ yp.ne']⟩
  have orig : (fun i=>y*ν i)=Y := by funext i;dsimp [ν,Y];field_simp
  have mx : (∑ i,X i)=1-y := by
    have mass := congrArg (fun f : V I=>∑ i,f i) (shore_decomposition w S)
    change (∑ i,(X i+shore w Sᶜ i))=∑ i,w i at mass
    rw [sum_add_distrib,my,hw.2] at mass;linarith
  have split : (fun i=>X i+y*ν i)=w := by
    calc _=(fun i=>X i+Y i) := funext (fun i=>congrArg (X i+·) (congrFun orig i))
         _=w := shore_decomposition w S
  have moved : T≤beta A (fun i=>X i+y*ν i) := split ▸ bad
  have bill := R4Rounding.costScale A ν y
  rw [orig] at bill
  change j=y^2*energy A ν at bill
  have norm : energy A ν=μ := by dsimp [μ];apply (eq_div_iff (pow_ne_zero 2 yp.ne')).mpr;rw [bill];ring
  have mean : (∑ i,ν i*d i)=r := by change form A ν ν=2*μ;rw [←norm];unfold energy R4Rounding.cost;ring
  have q0 : 0<q := by dsimp [q,p];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  have eq : s*q=μ-4*T*p^2 := div_mul_cancel₀ _ q0.ne'
  have scaled := proportional_shore A tf.symmetry hw Sᶜ my large.le bad
  refine ⟨law,(le_div_iff₀ (sq_pos_of_pos yp)).mpr scaled,?_,?_⟩
  · intro test
    have pure := pure_moment_guard A tf X ν (shore_nonneg hw _) law large t0 mx moved
      (by dsimp only;rw [norm];exact test)
    change 0≤(energy A ν*(1-2*q)-T/y^2)/q at pure
    rw [norm] at pure
    have tid : T/y^2=4*T*p^2 := by dsimp [p];field_simp;ring
    apply (le_of_mul_le_mul_right _ q0)
    rw [zero_mul];dsimp only [σ];rw [sub_mul,eq]
    have sig := (le_div_iff₀ q0).mp pure;rw [zero_mul,tid] at sig
    dsimp only [r];nlinarith only [sig]
  · have buy i := physical_site A tf X ν (shore_nonneg hw _) law large mx moved i
    have low i (hi : row A ν i≤q) := (buy i).1 hi
    have high i (hi : q≤row A ν i) := (buy i).2 hi
    have v := variance_purchase A tf.symmetry ν law p q (4*T) μ s (by linarith) (by dsimp [q];ring) eq q0
      (fun i hi=>by rw [←norm];exact (low i hi).1)
      (fun i hi=>by rw [←norm];exact (high i hi).1)
    change 0≤n ∧ (∑ i,ν i*(d i-(∑ k,ν k*d k))^2)≤_ ∧ _ at v
    rw [show 2*(4*T)*p=8*T*p by ring,mean] at v
    exact v
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.shore_moment_guards
