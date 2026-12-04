import Main_IntervalProducts
import R2_Replay
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def branchWeight (box : Box) (l r : ℤ) := if l≥r then (box.lo*R2Replay.scale)/unitScale else Box.ceilRatio (box.hi*R2Replay.scale) unitScale
def branchBill (box : Box) (l r : ℤ) :=
  let v:=branchWeight box l r
  (l*v+r*(R2Replay.scale-v))/R2Replay.scale

theorem cheaper_probability (box : Box) (l r : ℤ) (p : ℝ) (read : Encloses box p) :
    ((l:ℝ)-(r:ℝ))*((branchWeight box l r:ℝ)-p*(R2Replay.scale:ℝ))≤0 := by
  have sp : 0<(R2Replay.scale:ℝ) := by norm_num [R2Replay.scale]
  have us : 0<unitScale := by norm_num [unitScale]
  by_cases ge : l≥r
  · have floor:=integer_floor (box.lo*R2Replay.scale) unitScale (ne_of_gt us)
    simp only [Box.floorRatio,if_neg (not_lt_of_ge us.le),Int.cast_mul] at floor
    change ((box.lo*R2Replay.scale/unitScale:ℤ):ℝ)≤(box.lo:ℝ)*R2Replay.scale/scale at floor
    have low:=(div_le_iff₀ scale_pos).mpr read.1
    have ratio : (box.lo:ℝ)*R2Replay.scale/scale=(box.lo/scale)*(R2Replay.scale:ℝ) := by ring
    rw [ratio] at floor
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast ge)) (sub_nonpos.mpr (by simpa only [branchWeight,if_pos ge] using floor.trans (mul_le_mul_of_nonneg_right low sp.le)))
  · have ceil:=integer_ceil (box.hi*R2Replay.scale) unitScale (ne_of_gt us)
    simp only [Int.cast_mul] at ceil
    change (box.hi:ℝ)*R2Replay.scale/scale≤_ at ceil
    have high:=(le_div_iff₀ scale_pos).mpr read.2
    have ratio : (box.hi:ℝ)*R2Replay.scale/scale=(box.hi/scale)*(R2Replay.scale:ℝ) := by ring
    rw [ratio] at ceil
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge ge))) (sub_nonneg.mpr (by simpa only [branchWeight,if_neg ge] using (mul_le_mul_of_nonneg_right high sp.le).trans ceil))

theorem expectation_bill (box : Box) (l r : ℤ) (p L R : ℝ) (read : Encloses box p) (law : 0≤p ∧ p≤1)
    (left : (l:ℝ)/(R2Replay.scale:ℝ)≤L) (right : (r:ℝ)/(R2Replay.scale:ℝ)≤R) :
    (branchBill box l r:ℝ)/(R2Replay.scale:ℝ)≤p*L+(1-p)*R := by
  have ps : 0<R2Replay.scale := by norm_num [R2Replay.scale]
  have pos : 0<(R2Replay.scale:ℝ) := by exact_mod_cast ps
  let v:=branchWeight box l r
  have f:=Int.ediv_mul_le (l*v+r*(R2Replay.scale-v)) ps.ne'
  have bound : (branchBill box l r:ℝ)*R2Replay.scale≤(l:ℝ)*v+(r:ℝ)*(R2Replay.scale-v) := by exact_mod_cast f
  have prod:=cheaper_probability box l r p read
  change ((l:ℝ)-r)*((v:ℝ)-p*R2Replay.scale)≤0 at prod
  have b : (branchBill box l r:ℝ)≤p*l+(1-p)*r := by
    apply (mul_le_mul_iff_of_pos_right pos).mp;nlinarith only [prod,bound]
  have one:=mul_le_mul_of_nonneg_left left law.1
  have two:=mul_le_mul_of_nonneg_left right (sub_nonneg.mpr law.2)
  calc
    _ ≤ (p*l+(1-p)*r)/(R2Replay.scale:ℝ) := div_le_div_of_nonneg_right b pos.le
    _ = p*((l:ℝ)/(R2Replay.scale:ℝ))+(1-p)*((r:ℝ)/(R2Replay.scale:ℝ)) := by ring
    _ ≤ _ := add_le_add one two

theorem centred_chances (τ σ : ℝ) (left : 0<τ) (right : 0<σ) :
    let p:=σ/(τ+σ)
    (0<p ∧ p<1) ∧ p*τ+(1-p)*(-σ)=0 := by
  have pos:=add_pos left right
  exact ⟨⟨div_pos right pos,(div_lt_one pos).mpr (by linarith)⟩,by field_simp;ring⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.cheaper_probability
#print axioms SparseHalfSuite.ReplayBounds.expectation_bill
#print axioms SparseHalfSuite.ReplayBounds.centred_chances
