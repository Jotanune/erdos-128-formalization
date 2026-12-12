import Tariff.Tile00
import Tariff.Tile01
import Tariff.Tile02
import Tariff.Tile03
import Tariff.Tile04
import Tariff.Tile05
import Tariff.Tile06
import Tariff.Tile07
import Tariff.Tile08
import Tariff.Tile09
import Tariff.Tile10
import Tariff.Tile11
import Tariff.Tile12
import Tariff.Tile13
import Tariff.Tile14
import Tariff.Tile15
namespace L128.Tariff.Potential
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9990000
set_option maxRecDepth 8192

def Test (l r p q : ℝ) : Prop :=
  ∀ k : ℝ, l≤k → k≤r → ∀ u : ℝ, p≤u → u≤q → 0 < bridge k u
theorem divide0 {l r p q t : ℝ} (a : Test l t p q) (b : Test t r p q) : Test l r p q := by
  intro k hl hr
  rcases le_total k t with H|H
  · exact a k hl H
  exact b k H hr
theorem divide1 {l r p q t : ℝ} (a : Test l r p t) (b : Test l r t q) : Test l r p q := by
  intro k hl hr u hp hq
  rcases le_total u t with H|H
  · exact a k hl hr u hp H
  exact b k hl hr u H hq
theorem bridge_pos : Test cutoff (1/2) 0 cutoff :=
  (divide0 (divide1 (divide0 (divide1 (divide0 (divide1 cross0 (divide0 cross1 cross2)) cross3) (divide0 (divide1 (divide0 cross4 (divide1 cross5 cross6)) (divide0 cross7 (divide1 cross8 cross9))) (divide1 cross10 (divide0 (divide1 (divide0 cross11 cross12) (divide0 (divide1 cross13 cross14) cross15)) cross16)))) cross17) (divide0 (divide1 (divide0 cross18 (divide1 (divide0 (divide1 (divide0 cross19 (divide1 cross20 cross21)) cross22) (divide1 cross23 cross24)) (divide0 cross25 cross26))) (divide0 cross27 cross28)) (divide1 cross29 cross30))) cross31)

end
end L128.Tariff.Potential

#print axioms L128.Tariff.Potential.bridge_pos
