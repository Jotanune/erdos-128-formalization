import Main_DensityBernsteinBox0
import Main_DensityBernsteinBox1
import Main_DensityBernsteinBox2
import Main_DensityBernsteinBox3
import Main_DensityBernsteinBox4
import Main_DensityBernsteinBox5
import Main_DensityBernsteinBox6
import Main_DensityBernsteinBox7
namespace SparseHalfSuite.DensityWindow

theorem diluted_rectangles {x p : ℝ} (xl : 17/50≤x) (xh : x≤1/2)
    (pl : 1243/10000≤p) (ph : p≤13/100) :
    0<A0 x p (cap true p) ∨ (37/100≤x ∧ x≤21/50 ∧ 0<A1 x p (cap true p)) := by
  by_cases a : x≤37/100
  · exact Or.inl (Box0.positive xl a pl ph)
  by_cases b : x≤49/125
  · exact Or.inr ⟨le_of_not_ge a,by linarith,Box1.positive (le_of_not_ge a) b pl ph⟩
  by_cases c : x≤401/1000
  · exact Or.inr ⟨le_of_not_ge a,by linarith,Box2.positive (le_of_not_ge b) c pl ph⟩
  by_cases d : x≤21/50
  · exact Or.inr ⟨le_of_not_ge a,d,Box3.positive (le_of_not_ge c) d pl ph⟩
  exact Or.inl (Box4.positive (le_of_not_ge d) xh pl ph)

theorem explicit_rectangles {x p : ℝ} (xl : 17/50≤x) (xh : x≤1/2)
    (pl : 13/100≤p) (ph : p≤7/50) : 0<A0 x p (cap false p) := by
  by_cases a : x≤19/50
  · exact Box5.positive xl a pl ph
  by_cases b : x≤39/100
  · exact Box6.positive (le_of_not_ge a) b pl ph
  exact Box7.positive (le_of_not_ge b) xh pl ph

end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.diluted_rectangles
#print axioms SparseHalfSuite.DensityWindow.explicit_rectangles
