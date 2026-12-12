import Price.Stats
namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags Bank
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {f : Field}
def tagged (f : Field) (mark mask : ℕ) : ℝ :=
  if mark ≠ 0 ∧ mask.testBit (mark-1) = true then f.frac (f.idmap.read mask) else 0

def bitFee (f : Field) (s : Tile) : ℝ :=
  if s.xy then f.frac (f.idmap.read s.x) * f.frac (f.idmap.read s.y) else 0

theorem raw_tagged (f : Field) (s : Tile) (u : Point) :
    raw f s u = u.polarized (bitFee f s) (2*f.frac (f.idmap.read s.x)-1) (2*f.frac (f.idmap.read s.y)-1)
      (tagged f u.root s.x) (tagged f u.root s.y) := by
  by_cases h : u.root = 0
  · simp only [raw,bitFee,Point.polarized,h,if_true]
  · simp only [raw,bitFee,tagged,ne_eq,h,not_false_eq_true,true_and]

theorem fr (hg : 0 < (f.g:ℝ)) (i : ℕ) : (f.plus.read i:ℝ) = 2*f.g*f.frac i :=
  (mul_div_cancel₀ _ (show (2:ℝ)*f.g ≠ 0 by positivity)).symm

theorem delta (hg : 0 < (f.g:ℝ)) (i : ℕ) :
    (f.plus.read i:ℝ) - f.g = f.g*(2*f.frac i-1) := by rw [fr hg]; ring

theorem marked_eq (hg : 0 < (f.g:ℝ)) (i j : ℕ) :
    ((if i ≠ 0 ∧ j.testBit (i-1) = true then (f.plus.read (f.idmap.read j):ℤ) else 0 : ℤ):ℝ) =
      2*f.g*tagged f i j := by
  unfold tagged
  split_ifs
  · rw [Int.cast_natCast,fr hg]
  · simp

theorem edge_eq (hg : 0 < (f.g:ℝ)) (s : Tile) (q : ℤ) :
    ((if s.xy then q*(f.plus.read (f.idmap.read s.x):ℤ)*(f.plus.read (f.idmap.read s.y):ℤ)
                       else 0 : ℤ):ℝ) =
       4*f.g^2*(q:ℝ)*bitFee f s := by
  unfold bitFee
  split_ifs
  · simp only [Int.cast_mul,Int.cast_natCast,fr hg]
    ring
  · simp

theorem real_moments (hg : 0 < (f.g:ℝ)) (s : Tile) (r : ℕ) (c : Vec ℝ) :
    (vector f r s).atReal c =
      assess f.g (f.weighting.mkQ (f.idmap.read s.z) * f.weighting.mkQ (f.idmap.read s.w))
        (f.weighting.firstM (f.idmap.read s.z) (f.idmap.read s.w))
        (f.weighting.lastM (f.idmap.read s.z) (f.idmap.read s.w))
        (bitFee f s) (2*f.frac (f.idmap.read s.x)-1) (2*f.frac (f.idmap.read s.y)-1)
        (tagged f r s.x) (tagged f r s.y) c := by
  simp only [vector,Vec.atReal,assess,edge_eq hg,marked_eq hg,Int.cast_mul,Int.cast_add,Int.cast_sub,
    Int.cast_natCast,natQ,natX,natV,delta hg]

theorem moment (hf : f.test = true) (s : Tile) (u : Point) :
    (vector f u.root s).atReal (coefficients f.g u) = (4*(f.g:ℝ)^2) * charge f s u := by
  have hg : 0 < (f.g:ℝ) := by exact_mod_cast (Field.totals hf).1
  rw [real_moments hg,← scalar,charge,raw_tagged]

theorem integral (hf : f.test = true) {rs : List ℕ} {i : ℕ}
    (h : Respects f.roots (book8.get i) (pattern f) rs) (u : Point) :
    (statistics f u.root rs).atReal (coefficients f.g u) =
      4*(f.g:ℝ)^2 * ((contents f i).map (fun s => charge f s u)).sum := by
  rw [statistics_sum,contents,h]
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left (fun x _ => ?_))
  rw [moment hf];ring

end
end L128.Bound23.Price
#print axioms L128.Bound23.Price.integral
