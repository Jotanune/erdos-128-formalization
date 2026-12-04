import Main_PairedProfiles
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A purchase in the large shore and its complementary purchase in the entire graph. -/
theorem trace_purchase (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) (X Y : V I)
    (X0 : ∀ i,0≤X i) (Y0 : ∀ i,0≤Y i) (split : ∀ i,w i=X i+Y i) (v : I)
    (p q : ℝ) (p0 : 0≤p) (p1 : p≤1) (q0 : 0≤q) (q1 : q≤1) :
    let N := neighborMass A Y v
    let R i := Y i-N i
    let J := energy A R
    let j := energy A Y
    let C := form A Y X
    let z := form A N X
    p*(∑ i,N i)+q*(∑ i,R i)=1/2 →
      beta A w≤q^2*J+p*q*(j-J) ∧
      beta A w≤energy A X+(1-q)^2*J+(1-p)*(1-q)*(j-J)+(1-p)*z+(1-q)*(C-z) := by
  let N := neighborMass A Y v
  let R i := Y i-N i
  let f p q i := p*N i+q*R i
  have bn i : 0≤N i ∧ N i≤Y i := by rcases tf.entries v i with e|e <;> simp [N,neighborMass,e,Y0 i]
  have r0 i : 0≤R i := sub_nonneg.mpr (bn i).2
  have dollars p q : energy A (f p q)=q^2*energy A R+p*q*(energy A Y-energy A R) := by
    obtain ⟨re,ce⟩ := residual_energy A tf Y v
    have eq := R4Rounding.splitCost A tf.symmetry N R p q
    change energy A (f p q)=p^2*energy A N+q^2*energy A R+p*q*form A N R at eq
    change energy A R=energy A Y-form A N Y at re
    change form A N R=form A N Y at ce
    rw [show energy A N=0 from neighbor_zero A tf Y v,ce,show form A N Y=energy A Y-energy A R by linarith only [re]] at eq
    simpa using eq
  have join : (fun i=>1*N i+1*R i)=Y := by funext i;dsimp [R];ring
  have re := form_add_left A N R X 1 1
  rw [join] at re
  have other : (fun i=>w i-f p q i)=(fun i=>X i+f (1-p) (1-q) i) := by
    funext i;rw [split];dsimp [f,R];ring
  dsimp only;intro quota
  have m : (∑ i,f p q i)=1/2 := by simpa only [f,N,R,sum_add_distrib,←mul_sum] using quota
  have half : f p q∈halves w := by
    refine ⟨fun i=>⟨add_nonneg (mul_nonneg p0 (bn i).1) (mul_nonneg q0 (r0 i)),?_⟩,m⟩
    have b := add_le_add (mul_le_of_le_one_left (bn i).1 p1) (mul_le_of_le_one_left (r0 i) q1)
    rw [split];dsimp [f];change _≤N i+R i at b;dsimp [R] at b;linarith [X0 i]
  have comp : (fun i=>w i-f p q i)∈halves w := by
    exact ⟨fun i=>⟨sub_nonneg.mpr (half.1 i).2,sub_le_self _ (half.1 i).1⟩,by rw [sum_sub_distrib,hw.2,m];norm_num⟩
  have low := beta_le (A:=A) hw comp
  rw [other] at low
  have bill := R4Rounding.splitCost A tf.symmetry X (f (1-p) (1-q)) 1 1
  simp only [one_mul,one_pow,mul_one] at bill
  have cross := form_add_left A N R X (1-p) (1-q)
  change form A (f (1-p) (1-q)) X=_ at cross
  rw [form_symm tf.symmetry X _,cross,show form A R X=form A Y X-form A N X by linarith only [re]] at bill
  refine ⟨(beta_le (A:=A) hw half).trans_eq (dollars _ _),?_⟩
  change energy A (fun i=>X i+f (1-p) (1-q) i)=energy A X+energy A (f (1-p) (1-q))+_ at bill
  rw [dollars] at bill
  linarith only [low,bill]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.trace_purchase
