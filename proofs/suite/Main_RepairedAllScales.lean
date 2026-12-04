import Main_RepairedScale
import Main_RepairedCoverNumeric
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.RepairedPhysical
open SparseHalfSuite.ReplayBounds
noncomputable section

def extend (x : Fin 18→ℝ) (i : ℕ) := x ⟨i%18,Nat.mod_lt _ (by decide)⟩

theorem all_scales (x : Fin 18→ℝ) (inside : ∀ i : Fin 18,Encloses (SpectralReplay.get boxes i.val) (x i))
    (t : ℝ) (tp : 0≤t) : (4306971/164738000:ℝ)<clippedCharge graph (extend x) t := by
  have large : ∀ i : Fin 18,unitScale < 8*(R4.absB (SpectralReplay.get boxes i.val)).lo := by decide +kernel
  have absolute_floor (i : ℕ) : 1<8*|extend x i| := by
    let j : Fin 18 := ⟨i%18,Nat.mod_lt _ (by decide)⟩
    have low:=(absolute (inside j)).1
    have li : scale < 8*((R4.absB (SpectralReplay.get boxes j.val)).lo:ℝ) := by
      unfold scale;exact_mod_cast large j
    apply (mul_lt_mul_right scale_pos).mp
    dsimp only [extend] at *
    nlinarith only [li,low]
  have atScale (s : ℝ) (l : 0≤s) (h : s≤8) := scale_cover graph boxes (extend x) (by rfl)
    (by decide +kernel) (fun i hi=>by
      have hh : i<18:=hi
      simpa only [extend,Nat.mod_eq_of_lt hh] using inside ⟨i,hh⟩)
    20 0 (8*unitScale) scale_data s (by
      constructor
      · change ((0:ℤ):ℝ)≤s*scale;simpa using mul_nonneg l scale_pos.le
      · change s*scale≤((8*unitScale:ℤ):ℝ);push_cast;exact mul_le_mul_of_nonneg_right h scale_pos.le)
  rcases le_total t 8 with le|ge
  · exact atScale t tp le
  have equal : clippedSite (extend x) t=clippedSite (extend x) 8 := by
    funext i
    have gap:=absolute_floor i
    dsimp only [clippedSite]
    rcases le_total 0 (extend x i) with pos|neg
    · rw [abs_of_nonneg pos] at gap
      have e : 1≤8*extend x i:=gap.le
      have f := e.trans (mul_le_mul_of_nonneg_right ge pos)
      simp [min_eq_left e,min_eq_left f]
    · rw [abs_of_nonpos neg] at gap
      have e : 8*extend x i≤ -1 := by linarith
      have f := (mul_le_mul_of_nonpos_right ge neg).trans e
      rw [min_eq_right (by linarith : t*extend x i≤1),min_eq_right (by linarith : 8*extend x i≤1),
          max_eq_left f,max_eq_left e]
  have changeScale : clippedCharge graph (extend x) t=clippedCharge graph (extend x) 8 := by
    unfold clippedCharge;rw [equal]
  rw [changeScale];exact atScale 8 (by norm_num) le_rfl

end
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.all_scales
