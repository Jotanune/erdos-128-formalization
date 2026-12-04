import Main_ClipContraction
open Finset R3Spectral
namespace SparseHalfSuite.OddRepair
noncomputable section

theorem upper_endpoint {β m c B : ℝ} (m0 : 0≤m) (small : m≤1/20) (b0 : 0≤B)
    (budget : 8*(1+m)^2*β≤c+1/50+2*(3197/10000)*m)
    (endpoint : c+1/50+2*(3197/10000)*(1/20)=8*(1+1/20)^2*B)
    (slope : 8*B*(2+1/20+1/20)≤2*(3197/10000)) : β≤B := by
  have derivative := mul_le_mul_of_nonneg_left small (mul_nonneg (by norm_num : (0:ℝ)≤8) b0)
  have pay := mul_nonneg (show 0≤1/20-m by linarith)
    (show 0≤2*(3197/10000)-8*B*(2+1/20+m) by linarith)
  have eq : 8*(1+m)^2*B-(c+1/50+2*(3197/10000)*m)=
      (1/20-m)*(2*(3197/10000)-8*B*(2+1/20+m)) := by linear_combination -endpoint
  have p : 0<8*(1+m)^2 := by positivity
  exact le_of_mul_le_mul_left (le_trans budget (by linarith)) p

theorem regional {I : Type} [Fintype I] [DecidableEq I] (A : M I) (tf : R4Sphere.TF A)
    {w z : V I} (hw : capacities w) (density : form A w w≤3197/10000)
    (least : ∀ u : V I,R4Sphere.mass w u=1 → R4Sphere.en A w z≤R4Sphere.en A w u)
    (unit : R4Sphere.mass w z=1)
    (mean : |moment w (fun i=>clip (z i))|≤1/20)
    (loss : defect A w (fun i=>clip (z i))≤1/50) :
    (R4Sphere.UnweightedSignlessBound (15/94) → beta A w≤20291/846000 ∧ beta A w<3/125) ∧
    (R4Sphere.UnweightedSignlessBound (7/50) → beta A w≤2133/98000 ∧ beta A w<3/125) := by
  have cap : w∈stdSimplex ℝ I := hw
  have someSite : Nonempty I := by
    by_contra no
    letI : IsEmpty I := ⟨fun i=>no ⟨i⟩⟩
    have := unit;simp [R4Sphere.mass] at this
  letI : Nonempty I := someSite
  let u := fun i=>clip (z i)
  let m := |moment w u|
  have m0 : 0≤m := abs_nonneg _
  have bound := physical_repair A tf.symmetry hw u (fun i=>clip_box _)
  have decrease := clip_contracts A tf.symmetry
    (fun i j=>by rcases tf.entries i j with v|v; exact v.ge; exact zero_le_one.trans v.ge) hw z
  have bill {c : ℝ} (input : R4Sphere.UnweightedSignlessBound c) :
      8*(1+m)^2*beta A w≤c+1/50+2*(3197/10000)*m := by
    obtain ⟨e,eu,cheap⟩ := R4Sphere.normalizedRay A tf c input w cap
    have zlo := least e eu
    have d := mul_le_mul_of_nonneg_right density m0
    change 8*(1+m)^2*beta A w≤R4Sphere.en A w u+defect A w u+2*form A w w*m at bound
    change R4Sphere.en A w u≤_ at decrease
    change defect A w u≤_ at loss
    linarith
  constructor
  · intro input
    have rate : beta A w≤20291/846000 := upper_endpoint m0 mean (by norm_num) (bill input) (by norm_num) (by norm_num)
    exact ⟨rate,rate.trans_lt (by norm_num)⟩
  · intro input
    have rate : beta A w≤2133/98000 := upper_endpoint m0 mean (by norm_num) (bill input) (by norm_num) (by norm_num)
    exact ⟨rate,rate.trans_lt (by norm_num)⟩

end
end SparseHalfSuite.OddRepair
#print axioms SparseHalfSuite.OddRepair.upper_endpoint
#print axioms SparseHalfSuite.OddRepair.regional
