import HCBoard
import Coverage243
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def beta240Board : Array Nat := #[8917762,22028246,13109089,21244374,23072533,29528602,289429525,33690370,13118497,22020118,43007253,21237526,310413333,29534362,33762337,67444694,277349905,71900770,302066721,147418643,155844697,67436566,277351889,33752929,302055777,71896482,156404761,80094483,67779861,38872162,273155937,17115606,73531412,88900569,340023706,17108758,277873057,22085666,77660244,134549269,306351258,80376025,269125653,26414675,44375961,51729177,277441114,8884762,290099219,8890522,77961049,22238483,286367002,51750425,306614291,268785685]
def beta240Matrix : Nat := 5882339414543712384
theorem matrix240 : Catalogue.hosts8.getD 240 0 = beta240Matrix := by decide
theorem board240_0 : ∀ b : Fin 7, boardOK beta240Matrix (beta240Board.getD (7*0+b.val) 0) 0 b := by decide
theorem board240_1 : ∀ b : Fin 7, boardOK beta240Matrix (beta240Board.getD (7*1+b.val) 0) 1 b := by decide
theorem board240_2 : ∀ b : Fin 7, boardOK beta240Matrix (beta240Board.getD (7*2+b.val) 0) 2 b := by decide
theorem board240_3 : ∀ b : Fin 7, boardOK beta240Matrix (beta240Board.getD (7*3+b.val) 0) 3 b := by decide
theorem board240_4 : ∀ b : Fin 7, boardOK beta240Matrix (beta240Board.getD (7*4+b.val) 0) 4 b := by decide
theorem board240_5 : ∀ b : Fin 7, boardOK beta240Matrix (beta240Board.getD (7*5+b.val) 0) 5 b := by decide
theorem board240_6 : ∀ b : Fin 7, boardOK beta240Matrix (beta240Board.getD (7*6+b.val) 0) 6 b := by decide
theorem board240_7 : ∀ b : Fin 7, boardOK beta240Matrix (beta240Board.getD (7*7+b.val) 0) 7 b := by decide
theorem physical240 (a : Positions) (b : Fin 7) : boardOK (Catalogue.hosts8.getD 240 0) (beta240Board.getD (7*a.val+b.val) 0) a b := by
  rw [matrix240]
  fin_cases a <;> first | exact board240_0 b | exact board240_1 b | exact board240_2 b | exact board240_3 b | exact board240_4 b | exact board240_5 b | exact board240_6 b | exact board240_7 b
end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.physical240
