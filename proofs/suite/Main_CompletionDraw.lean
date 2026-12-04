import Main_CompletionPool
open Finset R3Spectral
namespace SparseHalfSuite.Completion
open Cuts Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {M : M I} {w : V I}

/- Charge a purchase supported on sites of price at most b/2. -/
omit [DecidableEq I] in theorem price_bill (U D g : V I) {b : ℝ} (g0 : ∀ i,0≤g i) (sub : ∀ i,g i≤D i)
    (price : ∀ i,0<D i → row M U i≤b/2) : form M g U≤(b/2)*(∑ i,g i) := by
  unfold form;rw [mul_comm,Finset.sum_mul]
  apply sum_le_sum;intro i _
  by_cases pos : 0<g i
  · exact mul_le_mul_of_nonneg_left (price i (pos.trans_le (sub i))) pos.le
  · simp [le_antisymm (le_of_not_gt pos) (g0 i)]

theorem half_purchase (tf : R4Sphere.TF M) (hw : capacities w) (U D g : V I)
    (u0 : ∀ i,0≤U i) (space : ∀ i,U i+D i≤w i) (g0 : ∀ i,0≤g i) (sub : ∀ i,g i≤D i)
    (quota : (∑ i,U i)+(∑ i,g i)=1/2) :
    beta M w≤energy M U+form M g U+energy M g := by
  have half : (fun i=>U i+g i)∈halves w := ⟨fun i=>⟨add_nonneg (u0 i) (g0 i),
    (add_le_add_left (sub i) _).trans (space i)⟩,by rwa [sum_add_distrib]⟩
  have split := R4Rounding.splitCost M tf.symmetry U g 1 1
  simp only [one_mul,one_pow] at split
  have bound := beta_le (A:=M) hw half
  rw [show energy M (fun i=>U i+g i)=_ from split,form_symm tf.symmetry U g] at bound
  linarith only [bound]

theorem abundant_draw (tf : R4Sphere.TF M) (hw : capacities w) (U D : V I) (v : I)
    (u0 : ∀ i,0≤U i) (d0 : ∀ i,0≤D i) (space : ∀ i,U i+D i≤w i)
    {b h : ℝ} (hs : 0<h) (mass : ∑ i,U i=b) (quota : b+h=1/2)
    (price : ∀ i,0<D i → row M U i≤b/2) (large : h≤row M D v) :
    beta M w≤energy M U+b*h/2 := by
  let N := neighborMass M D v
  let q := h/row M D v
  have pos := hs.trans_le large
  have q0 : 0≤q := div_nonneg hs.le pos.le
  have q1 : q≤1 := (div_le_one pos).mpr large
  have bounds i : 0≤N i ∧ N i≤D i := by
    rcases tf.entries v i with h|h <;> simp [N,neighborMass,h,d0 i]
  let g (i : I) := q*N i
  have g0 i : 0≤g i := mul_nonneg q0 (bounds i).1
  have sub i : g i≤D i := (mul_le_of_le_one_left (bounds i).1 q1).trans (bounds i).2
  have sum : (∑ i,g i)=h := by
    rw [show (∑ i,g i)=q*row M D v from (mul_sum ..).symm];exact div_mul_cancel₀ _ pos.ne'
  have paid := half_purchase tf hw U D g u0 space g0 sub (by rw [mass,sum];exact quota)
  have cost : energy M g=0 := by
    rw [show energy M g=q^2*energy M N from R4Rounding.costScale ..,neighbor_zero M tf D v,mul_zero]
  have bill := price_bill U D g g0 sub price
  rw [sum] at bill;linarith only [paid,cost,bill]

theorem scarce_draw (tf : R4Sphere.TF M) (hw : capacities w) (U D : V I) (v : I)
    (u0 : ∀ i,0≤U i) (d0 : ∀ i,0≤D i) (space : ∀ i,U i+D i≤w i)
    {b d h : ℝ} (mass : (∑ i,U i)=b) (exterior : (∑ i,D i)=d) (quota : b+h=1/2)
    (enough : h<d) (short : row M D v<h) (price : ∀ i,0<D i → row M U i≤b/2) :
    let N := neighborMass M D v
    let r := row M D v
    beta M w≤energy M U+form M N U+b*(h-r)/2+r*(h-r)+(h-r)^2/4 := by
  let N := neighborMass M D v
  let r := row M D v
  let F (i : I) := D i-N i
  have bounds i : 0≤N i ∧ N i≤D i := by
    rcases tf.entries v i with h|h <;> simp [N,neighborMass,h,d0 i]
  have f0 i : 0≤F i := sub_nonneg.mpr (bounds i).2
  have nsum : (∑ i,N i)=r := rfl
  have fsum : (∑ i,F i)=d-r := by simp only [F,sum_sub_distrib,exterior,nsum]
  let q := (h-r)/(d-r)
  have den : 0<d-r := by dsimp [r];linarith
  have q0 : 0≤q := div_nonneg (sub_nonneg.mpr short.le) den.le
  have q1 : q≤1 := (div_le_one den).mpr (by linarith)
  have eq : q*(d-r)=h-r := div_mul_cancel₀ _ den.ne'
  let g (i : I) := N i+q*F i
  have g0 i : 0≤g i := add_nonneg (bounds i).1 (mul_nonneg q0 (f0 i))
  have sub i : g i≤D i := by
    have slack := mul_le_of_le_one_left (f0 i) q1
    dsimp only [g,F] at *;linarith only [slack]
  have sum : (∑ i,g i)=h := by simp only [g,sum_add_distrib,←mul_sum,nsum,fsum,eq];ring
  have paid := half_purchase tf hw U D g u0 space g0 sub (by rw [mass,sum];exact quota)
  have prices := price_bill U D F f0 (fun i=>by dsimp [F];linarith only [(bounds i).1]) price
  rw [fsum] at prices
  have pricem := mul_le_mul_of_nonneg_left prices q0
  have cross := form_bound (A:=M) (fun i j=>by rcases tf.entries i j with z|z <;> simp [z])
    (fun i=>(bounds i).1) f0
  rw [nsum,fsum] at cross
  have edges := mul_le_mul_of_nonneg_left cross q0
  have mantel := mantel_weighted M tf F f0
  rw [fsum] at mantel
  have rest := mul_le_mul_of_nonneg_left mantel (sq_nonneg q)
  have expand := R4Rounding.splitCost M tf.symmetry N F 1 q
  have priceExpand := form_add_left M N F U 1 q
  simp only [one_mul,one_pow] at expand priceExpand
  have zero : energy M N=0 := neighbor_zero M tf D v
  have payid : q*(b/2*(d-r))=b*(h-r)/2 := by rw [←eq];ring
  have edgeid : q*(r*(d-r))=r*(h-r) := by rw [←eq];ring
  have sqid : q^2*(d-r)^2=(h-r)^2 := by rw [←eq];ring
  change energy M g=_ at expand
  change form M g U=_ at priceExpand
  dsimp only
  change beta M w≤energy M U+form M N U+b*(h-r)/2+r*(h-r)+(h-r)^2/4
  nlinarith only [paid,expand,zero,priceExpand,pricem,edges,rest,payid,edgeid,sqid]
end
end SparseHalfSuite.Completion
#print axioms SparseHalfSuite.Completion.price_bill
#print axioms SparseHalfSuite.Completion.half_purchase
#print axioms SparseHalfSuite.Completion.abundant_draw
#print axioms SparseHalfSuite.Completion.scarce_draw

