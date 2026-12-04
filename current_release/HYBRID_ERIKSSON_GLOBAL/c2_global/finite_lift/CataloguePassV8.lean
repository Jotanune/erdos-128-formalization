import CheckV8B0N20
import CheckV8B20N20
import CheckV8B40N20
import CheckV8B60N20
import CheckV8B80N20
import CheckV8B100N20
import CheckV8B120N20
import CheckV8B140N20
import CheckV8B160N20
import CheckV8B180N20
import CheckV8B200N20
import CheckV8B220N20
import CheckV8B240N20
import CheckV8B260N20
import CheckV8B280N20
import CheckV8B300N20
import CheckV8B320N20
import CheckV8B340N20
import CheckV8B360N20
import CheckV8B380N20
import CheckV8B400N10
import CoverageGlue
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem mergeV8_0_40 : ∀ j : Fin 40, matrixValid 8 (hosts8.getD (0+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 0 20 20 okCheckV8B0N20 okCheckV8B20N20
private theorem mergeV8_60_40 : ∀ j : Fin 40, matrixValid 8 (hosts8.getD (60+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 60 20 20 okCheckV8B60N20 okCheckV8B80N20
private theorem mergeV8_40_60 : ∀ j : Fin 60, matrixValid 8 (hosts8.getD (40+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 40 20 40 okCheckV8B40N20 mergeV8_60_40
private theorem mergeV8_0_100 : ∀ j : Fin 100, matrixValid 8 (hosts8.getD (0+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 0 40 60 mergeV8_0_40 mergeV8_40_60
private theorem mergeV8_100_40 : ∀ j : Fin 40, matrixValid 8 (hosts8.getD (100+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 100 20 20 okCheckV8B100N20 okCheckV8B120N20
private theorem mergeV8_160_40 : ∀ j : Fin 40, matrixValid 8 (hosts8.getD (160+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 160 20 20 okCheckV8B160N20 okCheckV8B180N20
private theorem mergeV8_140_60 : ∀ j : Fin 60, matrixValid 8 (hosts8.getD (140+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 140 20 40 okCheckV8B140N20 mergeV8_160_40
private theorem mergeV8_100_100 : ∀ j : Fin 100, matrixValid 8 (hosts8.getD (100+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 100 40 60 mergeV8_100_40 mergeV8_140_60
private theorem mergeV8_0_200 : ∀ j : Fin 200, matrixValid 8 (hosts8.getD (0+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 0 100 100 mergeV8_0_100 mergeV8_100_100
private theorem mergeV8_200_40 : ∀ j : Fin 40, matrixValid 8 (hosts8.getD (200+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 200 20 20 okCheckV8B200N20 okCheckV8B220N20
private theorem mergeV8_260_40 : ∀ j : Fin 40, matrixValid 8 (hosts8.getD (260+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 260 20 20 okCheckV8B260N20 okCheckV8B280N20
private theorem mergeV8_240_60 : ∀ j : Fin 60, matrixValid 8 (hosts8.getD (240+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 240 20 40 okCheckV8B240N20 mergeV8_260_40
private theorem mergeV8_200_100 : ∀ j : Fin 100, matrixValid 8 (hosts8.getD (200+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 200 40 60 mergeV8_200_40 mergeV8_240_60
private theorem mergeV8_320_40 : ∀ j : Fin 40, matrixValid 8 (hosts8.getD (320+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 320 20 20 okCheckV8B320N20 okCheckV8B340N20
private theorem mergeV8_300_60 : ∀ j : Fin 60, matrixValid 8 (hosts8.getD (300+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 300 20 40 okCheckV8B300N20 mergeV8_320_40
private theorem mergeV8_380_30 : ∀ j : Fin 30, matrixValid 8 (hosts8.getD (380+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 380 20 10 okCheckV8B380N20 okCheckV8B400N10
private theorem mergeV8_360_50 : ∀ j : Fin 50, matrixValid 8 (hosts8.getD (360+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 360 20 30 okCheckV8B360N20 mergeV8_380_30
private theorem mergeV8_300_110 : ∀ j : Fin 110, matrixValid 8 (hosts8.getD (300+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 300 60 50 mergeV8_300_60 mergeV8_360_50
private theorem mergeV8_200_210 : ∀ j : Fin 210, matrixValid 8 (hosts8.getD (200+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 200 100 110 mergeV8_200_100 mergeV8_300_110
private theorem mergeV8_0_410 : ∀ j : Fin 410, matrixValid 8 (hosts8.getD (0+j.val) 0) :=
  joinRange (P := fun i => matrixValid 8 (hosts8.getD (i) 0)) 0 200 210 mergeV8_0_200 mergeV8_200_210
theorem valid8 (i : Fin 410) : matrixValid 8 (hosts8.getD (i.val) 0) := by
  simpa only [Nat.zero_add] using mergeV8_0_410 i
end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.valid8
