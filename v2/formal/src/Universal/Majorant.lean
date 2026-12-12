import Universal.Branches
import Verify.Block

/-! S138, (6), (9), (10) including the density correction. Matrix
contractions are over the actual signature masses. The convex combination
requires a common field and a common squared multiplier. -/
namespace L128.Universal.Price
open Erdos128 PSD
noncomputable section
set_option maxHeartbeats 800000
variable {I : Type*} [Fintype I] {X Z V : I → I → ℝ} {q : I → ℝ}
variable {b d s A K k c r L C e W x v z ξ l h t : ℝ}

def signedMajor (A K k c d e W x v : ℝ) :=
  W*(e-K*d+A*d^2-c) + (k/2)*(x+d^2*v)

theorem signed_major (p : I → ℝ) (hk : 0 ≤ k) (hm : Semidefinite (block X Z V q))
    (h : (s-r)*max (-d) 0 ≤ signed A K k c d e) :
    (s-r)*(max (-d) 0 * mult q p) ≤
      signedMajor A K k c d e (mult q p) (quad X p) (quad V p) := by
  unfold signed at h
  unfold signedMajor
  linarith only [mul_le_mul_of_nonneg_right h (mult_nonneg q p),
    mul_le_mul_of_nonneg_left (block_bound hm p 1 d) hk]

def R (b s L C d e : ℝ) := e-2*b-((s-4*b)+L)*d/2-C*d^2/2
def U (b s L C d : ℝ) := s-4*b-L+C*d
def price (b s L C d e W x v : ℝ) :=
  W * R b s L C d e + ((U b s L C d)^2*x+d^2*v)/4

theorem Branches.residue (hb : Branches b r L C d e) (s : ℝ) :
    (s-r)*max (-d) 0 ≤ R b s L C d e + U b s L C d * |d| / 2 := by
  unfold R U
  rcases le_total 0 d with hd|hd
  · rw [max_eq_right (neg_nonpos.mpr hd),abs_of_nonneg hd]
    linarith only [hb.heavy hd]
  · rw [max_eq_left (neg_nonneg.mpr hd),abs_of_nonpos hd]
    linarith only [hb.light hd]

theorem Branches.major (hb : Branches b r L C d e) (hw : 0 ≤ W)
    (bound : 2*U b s L C d*|d| * W ≤ (U b s L C d)^2*x+d^2*v) :
    (s-r)*(max (-d) 0*W) ≤ price b s L C d e W x v := by
  unfold price
  linarith only [bound,mul_le_mul_of_nonneg_left (hb.residue s) hw]

theorem Branches.matrix (hb : Branches b r L C d e) (hm : Semidefinite (block X Z V q))
    (p : I → ℝ) (s : ℝ) :
    (s-r)*(max (-d) 0 * mult q p) ≤
      price b s L C d e (mult q p) (quad X p) (quad V p) :=
  hb.major (mult_nonneg q p) (block_bound hm p _ d)

theorem Branches.scalar (hb : Branches b r L C d e) (hz : 0 < z) (s : ℝ) :
    (s-r)*(max (-d) 0 * 1) ≤ price b s L C d e 1 (1/z) z :=
  hb.major (by norm_num) (scalar_bound hz _ _)

def corrected (b s L C d e W x v r ξ : ℝ) :=
  price b s L C d e W x v + (s-ξ)*(r-s)*x/4

theorem exact_corr (he : r = l+t*(h-l)) :
    (1-t)*corrected b l L C d e W x v r ξ +
      t*corrected b h L C d e W x v r ξ = price b r L C d e W x v := by
  rw [he]
  unfold corrected price R U
  ring

theorem saved (he : r = l+t*(h-l)) :
    (1-t)*price b l L C d e W x v + t*price b h L C d e W x v =
      price b r L C d e W x v + (r-l)*(h-r)*x/4 := by
  rw [← exact_corr (b:=b) (L:=L) (C:=C) (d:=d) (e:=e) (W:=W) (x:=x) (v:=v) (ξ:=l) he]
  unfold corrected
  rw [he]
  ring

theorem Branches.density_corr (hb : Branches b r L C d e)
    (hw : 0 ≤ W) (hm : ∀ u, 2*u*|d| * W ≤ u^2*x+d^2*v)
    (hne : l < h) (ξ : ℝ) :
    let t := (r-l)/(h-l)
    0 ≤ (1-t)*corrected b l L C d e W x v r ξ +
      t*corrected b h L C d e W x v r ξ := by
  have he : r = l+(r-l)/(h-l)*(h-l) := by
    rw [div_mul_cancel₀ _ (sub_pos.mpr hne).ne']
    ring
  dsimp only
  rw [exact_corr he]
  simpa only [sub_self,zero_mul] using hb.major (s:=r) hw (hm _)

theorem extracts {a b : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (h : 0 ≤ (1-t)*a+t*b) :
    0 ≤ (1-t)^2*(2*a)+2*t*(1-t)*b+t^2*0 ∧
    0 ≤ (1-t)^2*0+2*t*(1-t)*a+t^2*(2*b) := by
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hu) h]
  · linarith only [mul_nonneg ht h]

end
end L128.Universal.Price
#print axioms L128.Universal.Price.signed_major
#print axioms L128.Universal.Price.Branches.matrix
#print axioms L128.Universal.Price.Branches.density_corr
