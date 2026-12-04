import Main_ForestGraphCoordinates
import Main_ForestDirectPhysical
import Main_ForestCellGrid
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section

def CutAmounts.h (z : CutAmounts) := z.x/z.y
def CutAmounts.p (z : CutAmounts) := 1/(2*z.y)
def CutAmounts.price (z : CutAmounts) (cap : ℝ) :=
  ((z.t-cap+z.y^2*(z.r/2))/z.y^2)/z.q
def CutAmounts.slope (z : CutAmounts) (cap : ℝ) :=
  (z.h*z.L+z.r/2-z.price cap-4*z.t*z.p^2)/z.p
def CutAmounts.directJ (z : CutAmounts) (cap n : ℝ) :=
  (z.r*(z.h/2-z.price cap)+z.slope cap*n-4*z.t*n^2)/z.h
def CutAmounts.directB (z : CutAmounts) (cap n j : ℝ) :=
  4*((z.r/2*max 0 (z.h/2-z.price cap)+max 0 (z.slope cap)*n)/z.h)+2*j

def DirectRange (z : CutAmounts) (n : ℝ) : Prop :=
  max 0 (z.q-z.r)≤n ∧ n≤z.q ∧ (z.q≤z.D → 0<z.D → n≤z.q*(1-z.r/z.D)) ∧
  (4+4*z.t)*n^2+(4*(z.r-z.q)-(z.s-2*(4*z.t)*z.p))*n≤z.r*(z.s-z.r)

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem direct_block_witness (P : M X) (G : M Y) (R : X→Y→Bool) (π : V X) (ν : V Y)
    (p : capacities π) (v : capacities ν) (z : CutAmounts) (cap : ℝ)
    (xp : 0<z.x) (yp : 1/2<z.y) (total : z.x+z.y=1) (tp : 0<z.t)
    (rId : pairSum ν G=z.r) (LId : average π (fun i=>average ν (fun j=>bit (R i j)))=z.L)
    (upper : ∀ i,0<ν i → row G ν i≤z.D) :
    let A := blockGraph P G (fun a i=>bit (R a i))
    let w := mixedMass z.x z.y π ν
    R4Sphere.TF A → insideCost A w firstShore≤cap → z.t≤beta A w →
    let W j := average π (fun i=>bit (R i j))
    let J := average ν (fun i=>row G ν i*(1/2-W i))
    let B := average ν (fun i=>row G ν i*|2*W i-1|)
    ∃ n,DirectRange z n ∧ J≤z.directJ cap n ∧ B≤z.directB cap n J := by
  intro A w tf cheap bad W J B
  let ξ := shore w firstShore
  let Z := shore w firstShoreᶜ
  let η i := Z i/z.y
  let d := row G ν
  let n := average ν (fun i=>max 0 (z.q-d i))
  have y0 : 0<z.y := by linarith
  have h0 : 0<z.h := div_pos xp y0
  have q0 : 0<z.q := by
    unfold CutAmounts.q;exact sub_pos.mpr ((div_lt_one (show 0<2*z.y by linarith)).mpr (by linarith))
  have hw := mixed_probability π ν p v xp.le y0.le total
  obtain ⟨mx,my,mu,eY,r,L,read⟩:=normalized_first_fields P G R π ν p v xp y0
  rw [rId] at mu eY r;rw [LId] at L
  change (∑ i,shore w firstShoreᶜ i)=z.y at my
  have law : capacities η := ⟨fun i=>div_nonneg (shore_nonneg hw _ i) y0.le,by
    simp only [η,Z,div_eq_mul_inv,←sum_mul,my,mul_inv_cancel₀ y0.ne']⟩
  have restore : (fun i=>ξ i+z.y*η i)=w := by
    have eq : (fun i=>ξ i+z.y*η i)=(fun i=>ξ i+Z i) := by funext i;dsimp [η];field_simp
    rw [eq];exact shore_decomposition w firstShore
  have price : z.price cap≤((z.t-energy A ξ)/z.y^2)/z.q := by
    apply div_le_div_of_nonneg_right _ q0.le
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    change energy A ξ+energy A Z≤cap at cheap
    change energy A Z=z.y^2*(z.r/2) at eY
    linarith only [cheap,eY]
  have facts := direct_moment_necessities A tf ξ η (shore_nonneg hw _) law xp yp mx total tp
    (by rw [restore];exact bad) price
  dsimp only at facts
  have neg := read (fun d _=>max 0 (z.q-d))
  have mid := read (fun d W=>d*(1/2-W))
  have bias := read (fun d W=>d*|2*W-1|)
  change average η (fun i=>max 0 (z.q-row A η i))=n at neg
  change average η (fun i=>row A η i*(1/2-row A ξ i/z.x))=J at mid
  change average η (fun i=>row A η i*|2*(row A ξ i/z.x)-1|)=B at bias
  change average η (row A η)=z.r at r
  change energy A η=z.r/2 at mu
  change average η (fun i=>row A ξ i/z.x)=z.L at L
  have sId : (z.r/2-4*z.t*z.p^2)/z.q=z.s := by unfold CutAmounts.s CutAmounts.p;field_simp;ring
  change (4+4*z.t)*(average η (fun i=>max 0 (z.q-row A η i)))^2+_≤_ ∧ _ ∧ _ at facts
  dsimp only [CutAmounts.q] at neg
  simp only [CutAmounts.q,neg,mid,bias,r,mu,L] at facts
  have clean : (4+4*z.t)*n^2+(4*(z.r-z.q)-(z.s-2*(4*z.t)*z.p))*n≤z.r*(z.s-z.r) ∧
      z.h*J≤z.r*(z.h/2-z.price cap)+z.slope cap*n-4*z.t*n^2 ∧ B≤z.directB cap n J := by
    rw [←sId];exact facts
  have dn i : 0≤d i := sum_nonneg (fun j _=>mul_nonneg
    (by rcases tf.entries (.inr i) (.inr j) with h|h <;> change G i j=_ at h <;> simp [h]) (v.1 j))
  obtain ⟨lo,hi,tip⟩:=negative_part_range ν d v q0.le (fun i _=>dn i) upper
  have rd : average ν d=z.r := (pair_as_row ν G).symm.trans rId
  rw [rd] at lo tip
  exact ⟨n,⟨lo,hi,tip,clean.1⟩,(le_div_iff₀ h0).mpr (by rw [mul_comm];exact clean.2.1),clean.2.2⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.direct_block_witness
