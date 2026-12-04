import Main_IntervalEnergy
import Main_PolicyFaceState
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def clippedSite (x : ℕ → ℝ) (t : ℝ) (i : ℕ) := max (-1) (min 1 (t*x i))
def clippedCharge (g : Graph) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  let w := vertexWeight g
  let d := fun i => w i*clippedSite x t i
  let m := |((List.range g.units.size).map d).sum|
  let e := upperEnergy g w
  (2*(e+upperEnergy g d)+4*e*m)/(8*(1+m)^2)

theorem cell_cost (g : Graph) (v : Vec) (x : ℕ → ℝ) (t : ℝ) (l h : ℤ)
    (size : v.size=g.units.size) (mass : g.units.toList.sum≠0)
    (vx : ∀ i<g.units.size, Encloses (SpectralReplay.get v i) (x i))
    (inside : Encloses ⟨l,h⟩ t) (checked : R4.cell g v l h=true) :
    (4306971/164738000:ℝ)<clippedCharge g x t := by
  let w := vertexWeight g
  let d := fun i => w i*clippedSite x t i
  let u := v.map fun a => R4.clipB ((⟨l,h⟩:Box).mul a)
  let weighted := makeV u.size fun i => (SpectralReplay.get g.W i).mul (SpectralReplay.get u i)
  let m := |((List.range g.units.size).map d).sum|
  let boxM := R4.absB (sumV weighted)
  let e := upperEnergy g w
  let z' := upperEnergy g d
  let num := (((g.E g.W).add (g.E weighted)).mul (Box.whole 2)).add (((Box.whole 4).mul (g.E g.W)).mul boxM)
  let den := ((one.add boxM).mul (one.add boxM)).mul (Box.whole 8)
  have su : u.size=g.units.size := by simpa [u] using size
  have wu i (hi : i<g.units.size) := graph_weight_read g mass i hi
  have du i (hi : i<g.units.size) : Encloses (SpectralReplay.get weighted i) (d i) := by
    have vi : i<v.size := size ▸ hi
    rw [show SpectralReplay.get weighted i=(SpectralReplay.get g.W i).mul (SpectralReplay.get u i) from make_coord _ _ _ (su ▸ hi)]
    apply product (wu i hi)
    rw [mapped_entry v _ i vi]
    apply clip (product inside ?_)
    simpa [SpectralReplay.get,vi] using vx i hi
  have sumd : Encloses (sumV weighted) (((List.range g.units.size).map d).sum) := by
    have p := sum_made u.size (fun i => (SpectralReplay.get g.W i).mul (SpectralReplay.get u i)) d (by
      intro i hi
      have hh := du i (su ▸ hi)
      rwa [show SpectralReplay.get weighted i=_ from make_coord _ _ _ hi] at hh)
    simpa only [weighted,su] using p
  have md : Encloses boxM m := absolute sumd
  have ed : Encloses (g.E g.W) e := graph_energy _ _ _ wu
  have zd : Encloses (g.E weighted) z' := graph_energy _ _ _ du
  have nr : Encloses num (2*(e+z')+4*e*m) := by
    have a := sum (product (sum ed zd) (whole 2)) (product (product (whole 4) ed) md)
    norm_num only [Int.cast_ofNat] at a
    simpa only [mul_comm (e+z') 2] using a
  have dr : Encloses den (8*(1+m)^2) := by
    have a := sum (whole 1) md
    have b := product (product a a) (whole 8)
    norm_num only [Int.cast_one,Int.cast_ofNat] at b
    simpa only [sq,mul_comm (8:ℝ) _,one] using b
  have check : 4306971*den.hi<164738000*num.lo := of_decide_eq_true checked
  have scaleCheck : (4306971:ℝ)*den.hi<164738000*num.lo := by exact_mod_cast check
  have pos : 0<8*(1+m)^2 := by dsimp [m]; positivity
  change _ < (2*(e+z')+4*e*m)/(8*(1+m)^2)
  apply (lt_div_iff₀ pos).mpr
  have hscaled : (4306971*(8*(1+m)^2))*scale < (164738000*(2*(e+z')+4*e*m))*scale := by
    linarith only [mul_le_mul_of_nonneg_left dr.2 (by norm_num : (0:ℝ)≤4306971),
                   mul_le_mul_of_nonneg_left nr.1 (by norm_num : (0:ℝ)≤164738000),scaleCheck]
  linarith only [(mul_lt_mul_right scale_pos).mp hscaled]

theorem scale_cover (g : Graph) (v : Vec) (x : ℕ → ℝ) (size : v.size=g.units.size)
    (mass : g.units.toList.sum≠0) (vx : ∀ i<g.units.size, Encloses (SpectralReplay.get v i) (x i))
    (k : ℕ) (l h : ℤ) (checked : R4.cover g v l h k=true) (t : ℝ) (inside : Encloses ⟨l,h⟩ t) :
    (4306971/164738000:ℝ)<clippedCharge g x t := by
  induction k generalizing l h with
  | zero => exact cell_cost g v x t l h size mass vx inside checked
  | succ k ih =>
    have choices : R4.cell g v l h=true ∨ (R4.cover g v l ((l+h)/2) k && R4.cover g v ((l+h)/2) h k)=true := by simpa only [R4.cover,Bool.or_eq_true] using checked
    rcases choices with pass|split
    · exact cell_cost g v x t l h size mass vx inside pass
    · simp only [Bool.and_eq_true] at split
      obtain ⟨left,right⟩:=split
      rcases le_total (t*scale) (((l+h)/2:ℤ):ℝ) with le|ge
      · exact ih _ _ left ⟨inside.1,le⟩
      · exact ih _ _ right ⟨ge,inside.2⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.cell_cost
#print axioms SparseHalfSuite.ReplayBounds.scale_cover
