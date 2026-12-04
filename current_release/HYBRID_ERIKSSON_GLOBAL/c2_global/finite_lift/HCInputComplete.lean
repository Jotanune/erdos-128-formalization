import CoverageGlue
import HCInput0N20
import HCInput20N20
import HCInput40N20
import HCInput60N20
import HCInput80N20
import HCInput100N20
import HCInput120N20
import HCInput140N20
import HCInput160N20
import HCInput180N20
import HCInput200N20
import HCInput220N20
import HCInput240N20
import HCInput260N20
import HCInput280N20
import HCInput300N20
import HCInput320N20
import HCInput340N20
import HCInput360N20
import HCInput380N20
import HCInput400N10
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem physicalInput : ∀ h : Fin 410,inputOK h.val := by simpa only [Nat.zero_add] using (Catalogue.joinRange 0 20 390 okHCInput0N20 (Catalogue.joinRange 20 20 370 okHCInput20N20 (Catalogue.joinRange 40 20 350 okHCInput40N20 (Catalogue.joinRange 60 20 330 okHCInput60N20 (Catalogue.joinRange 80 20 310 okHCInput80N20 (Catalogue.joinRange 100 20 290 okHCInput100N20 (Catalogue.joinRange 120 20 270 okHCInput120N20 (Catalogue.joinRange 140 20 250 okHCInput140N20 (Catalogue.joinRange 160 20 230 okHCInput160N20 (Catalogue.joinRange 180 20 210 okHCInput180N20 (Catalogue.joinRange 200 20 190 okHCInput200N20 (Catalogue.joinRange 220 20 170 okHCInput220N20 (Catalogue.joinRange 240 20 150 okHCInput240N20 (Catalogue.joinRange 260 20 130 okHCInput260N20 (Catalogue.joinRange 280 20 110 okHCInput280N20 (Catalogue.joinRange 300 20 90 okHCInput300N20 (Catalogue.joinRange 320 20 70 okHCInput320N20 (Catalogue.joinRange 340 20 50 okHCInput340N20 (Catalogue.joinRange 360 20 30 okHCInput360N20 (Catalogue.joinRange 380 20 10 okHCInput380N20 okHCInput400N10))))))))))))))))))))
end HybridFiniteLift.HC.Vertical

