import Inertia_PieceBounds
import Inertia_CoverExact
namespace SparseHalfSuite.PieceCover
noncomputable section

theorem cover_sound {b : Box} {p q : ℕ} (receipt : Receipt b p q) {a u v : ℝ} (h : Contains b a u v)
    (constraints : Feasible a u v) : price a u v≤20*S^4 := by
  induction receipt with
  | paid ok good => exact (enclosure ok h).trans (by exact_mod_cast good)
  | empty ok bad => exact (exclude ok h constraints bad).elim
  | @splitA b m p q r s l t ih jh =>
    rcases h with ⟨al,au,ul,uu,vl,vu⟩
    rcases le_total a (m:ℝ) with z|z
    · exact ih ⟨al,z,ul,uu,vl,vu⟩
    · exact jh ⟨z,au,ul,uu,vl,vu⟩
  | @splitU b m p q r s l t ih jh =>
    rcases h with ⟨al,au,ul,uu,vl,vu⟩
    rcases le_total u (m:ℝ) with z|z
    · exact ih ⟨al,au,ul,z,vl,vu⟩
    · exact jh ⟨al,au,z,uu,vl,vu⟩
  | @splitV b m p q r s l t ih jh =>
    rcases h with ⟨al,au,ul,uu,vl,vu⟩
    rcases le_total v (m:ℝ) with z|z
    · exact ih ⟨al,au,ul,uu,vl,z⟩
    · exact jh ⟨al,au,ul,uu,z,vu⟩

def momentUnit (t : ℝ) := if 2*t≤1 then t else t^2+(1-t)^2

theorem scale_moment (t : ℝ) : F (S*t)=S^2*momentUnit t := by
  have sp := scale_pos
  have test : 2*(S*t)≤S ↔ 2*t≤1 := by
    have eq : S*(2*t)≤S*1 ↔ 2*t≤1 := mul_le_mul_left sp
    simpa [mul_assoc,mul_left_comm,mul_comm] using eq
  unfold F momentUnit
  by_cases low : 2*t≤1
  · rw [if_pos low,if_pos (test.mpr low)];ring
  · rw [if_neg low,if_neg (fun x=>low (test.mp x))];ring

/-- Global real bound on the two shore masses and the relative maxima. -/
theorem petersen_interface {a u v : ℝ} (a0 : 1/2≤a) (a1 : a≤7/11)
    (u0 : 0≤u) (u1 : u≤1) (v0 : 0≤v) (v1 : v≤1)
    (r1 : 8*a*u≤7*(1-a)) (r2 : 8*(1-a)*v≤7*a) :
    2*a^2*momentUnit u+2*(1-a)^2*momentUnit v+
      a*(1-a)*(15/2-(33/10)*max u v)≤2 := by
  have cover : Contains root (S*a) (S*u) (S*v) := by
    norm_num [Contains,root,scale,S]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  have allowed : Feasible (S*a) (S*u) (S*v) := by
    unfold Feasible;norm_num [S,scale];constructor <;> linarith
  have paid := cover_sound exact_cover cover allowed
  unfold price at paid
  have mx : max (S*u) (S*v)=S*max u v := by
    rcases le_total u v with h|h
    · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h scale_pos.le)]
    · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h scale_pos.le)]
  rw [scale_moment,scale_moment,mx] at paid
  norm_num [S,scale] at paid
  linarith only [paid]

end
end SparseHalfSuite.PieceCover
#print axioms SparseHalfSuite.PieceCover.cover_sound
#print axioms SparseHalfSuite.PieceCover.scale_moment
#print axioms SparseHalfSuite.PieceCover.petersen_interface
