import HCLaneAt0N40
import HCLaneAt40N40
import HCLaneAt80N40
import HCLaneAt120N40
import HCLaneAt160N40
import HCLaneAt200N40
import HCLaneAt240N40
import HCLaneAt280N40
import HCLaneAt320N40
import HCLaneAt360N40
import HCLaneAt400N40
import HCLaneAt440N40
import HCLaneAt480N40
import HCLaneAt520N40
import HCLaneAt560N40
import HCLaneAt600N40
import HCLaneAt640N40
import HCLaneAt680N40
import CoverageGlue
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private theorem mergeLane0_80 : ∀ j : Fin 80, (fun i : Nat => laneCorrect i) (0+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 0 40 40 okHCLaneAt0N40 okHCLaneAt40N40
private theorem mergeLane80_80 : ∀ j : Fin 80, (fun i : Nat => laneCorrect i) (80+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 80 40 40 okHCLaneAt80N40 okHCLaneAt120N40
private theorem mergeLane0_160 : ∀ j : Fin 160, (fun i : Nat => laneCorrect i) (0+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 0 80 80 mergeLane0_80 mergeLane80_80
private theorem mergeLane160_80 : ∀ j : Fin 80, (fun i : Nat => laneCorrect i) (160+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 160 40 40 okHCLaneAt160N40 okHCLaneAt200N40
private theorem mergeLane280_80 : ∀ j : Fin 80, (fun i : Nat => laneCorrect i) (280+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 280 40 40 okHCLaneAt280N40 okHCLaneAt320N40
private theorem mergeLane240_120 : ∀ j : Fin 120, (fun i : Nat => laneCorrect i) (240+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 240 40 80 okHCLaneAt240N40 mergeLane280_80
private theorem mergeLane160_200 : ∀ j : Fin 200, (fun i : Nat => laneCorrect i) (160+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 160 80 120 mergeLane160_80 mergeLane240_120
private theorem mergeLane0_360 : ∀ j : Fin 360, (fun i : Nat => laneCorrect i) (0+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 0 160 200 mergeLane0_160 mergeLane160_200
private theorem mergeLane360_80 : ∀ j : Fin 80, (fun i : Nat => laneCorrect i) (360+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 360 40 40 okHCLaneAt360N40 okHCLaneAt400N40
private theorem mergeLane440_80 : ∀ j : Fin 80, (fun i : Nat => laneCorrect i) (440+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 440 40 40 okHCLaneAt440N40 okHCLaneAt480N40
private theorem mergeLane360_160 : ∀ j : Fin 160, (fun i : Nat => laneCorrect i) (360+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 360 80 80 mergeLane360_80 mergeLane440_80
private theorem mergeLane520_80 : ∀ j : Fin 80, (fun i : Nat => laneCorrect i) (520+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 520 40 40 okHCLaneAt520N40 okHCLaneAt560N40
private theorem mergeLane640_80 : ∀ j : Fin 80, (fun i : Nat => laneCorrect i) (640+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 640 40 40 okHCLaneAt640N40 okHCLaneAt680N40
private theorem mergeLane600_120 : ∀ j : Fin 120, (fun i : Nat => laneCorrect i) (600+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 600 40 80 okHCLaneAt600N40 mergeLane640_80
private theorem mergeLane520_200 : ∀ j : Fin 200, (fun i : Nat => laneCorrect i) (520+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 520 80 120 mergeLane520_80 mergeLane600_120
private theorem mergeLane360_360 : ∀ j : Fin 360, (fun i : Nat => laneCorrect i) (360+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 360 160 200 mergeLane360_160 mergeLane520_200
private theorem mergeLane0_720 : ∀ j : Fin 720, (fun i : Nat => laneCorrect i) (0+j.val) := Catalogue.joinRange (P := fun i : Nat => laneCorrect i) 0 360 360 mergeLane0_360 mergeLane360_360
theorem allPairLanes (r : Fin 720) : laneCorrect r.val := by
  simpa only [Nat.zero_add] using mergeLane0_720 r
end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.allPairLanes
