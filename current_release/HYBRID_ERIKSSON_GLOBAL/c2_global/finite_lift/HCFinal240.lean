import HCCost240At0
import HCCost240At2
import HCCost240At4
import HCCost240At6
import HCCost240At8
import HCCost240At10
import HCCost240At12
import HCLaneAll
import HCReceiverAll
namespace HybridFiniteLift.HC
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem price240_0 : orbit8 (host hc0 threshold cap) (Catalogue.representative 240) = ((4399696 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc0 ∈ actual := by simp [actual]
  exact (quote_board hc0 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc0 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_0)
theorem price240_1 : orbit8 (host hc1 threshold cap) (Catalogue.representative 240) = ((0 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc1 ∈ actual := by simp [actual]
  exact (quote_board hc1 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc1 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_1)
theorem price240_2 : orbit8 (host hc2 threshold cap) (Catalogue.representative 240) = ((0 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc2 ∈ actual := by simp [actual]
  exact (quote_board hc2 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc2 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_2)
theorem price240_3 : orbit8 (host hc3 threshold cap) (Catalogue.representative 240) = ((3119696 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc3 ∈ actual := by simp [actual]
  exact (quote_board hc3 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc3 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_3)
theorem price240_4 : orbit8 (host hc4 threshold cap) (Catalogue.representative 240) = ((-1514928 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc4 ∈ actual := by simp [actual]
  exact (quote_board hc4 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc4 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_4)
theorem price240_5 : orbit8 (host hc5 threshold cap) (Catalogue.representative 240) = ((2082384 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc5 ∈ actual := by simp [actual]
  exact (quote_board hc5 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc5 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_5)
theorem price240_6 : orbit8 (host hc6 threshold cap) (Catalogue.representative 240) = ((4399696 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc6 ∈ actual := by simp [actual]
  exact (quote_board hc6 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc6 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_6)
theorem price240_7 : orbit8 (host hc7 threshold cap) (Catalogue.representative 240) = ((2078504 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc7 ∈ actual := by simp [actual]
  exact (quote_board hc7 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc7 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_7)
theorem price240_8 : orbit8 (host hc8 threshold cap) (Catalogue.representative 240) = ((-473736 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc8 ∈ actual := by simp [actual]
  exact (quote_board hc8 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc8 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_8)
theorem price240_9 : orbit8 (host hc9 threshold cap) (Catalogue.representative 240) = ((-5112240 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc9 ∈ actual := by simp [actual]
  exact (quote_board hc9 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc9 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_9)
theorem price240_10 : orbit8 (host hc10 threshold cap) (Catalogue.representative 240) = ((0 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc10 ∈ actual := by simp [actual]
  exact (quote_board hc10 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc10 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_10)
theorem price240_11 : orbit8 (host hc11 threshold cap) (Catalogue.representative 240) = ((3119696 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc11 ∈ actual := by simp [actual]
  exact (quote_board hc11 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc11 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_11)
theorem price240_12 : orbit8 (host hc12 threshold cap) (Catalogue.representative 240) = ((4399696 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc12 ∈ actual := by simp [actual]
  exact (quote_board hc12 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc12 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_12)
theorem price240_13 : orbit8 (host hc13 threshold cap) (Catalogue.representative 240) = ((-238808 : Int):ℝ)/(evalDen:ℝ) := by
  have hq : hc13 ∈ actual := by simp [actual]
  exact (quote_board hc13 hq 240 beta240Board physical240 allPairLanes (fun k => allReceivers k hc13 hq)).trans
    (congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) cost240_13)
end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.price240_0
#print axioms HybridFiniteLift.HC.price240_13
