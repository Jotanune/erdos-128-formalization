import HCDecisionTree
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def tree0 : Decision := (.branch 0 (.branch 3 (.branch 5 .yes (.branch 1 .no (.branch 2 (.branch 4 .yes .no) .no))) (.branch 5 (.branch 1 (.branch 2 .no (.branch 4 .no .yes)) .no) .no)) (.branch 3 (.branch 5 (.branch 1 .no (.branch 4 .yes .no)) .no) .no))
theorem treeGood0 : ∀ j : Fin 64, decisionBit tree0 j.val = hc0.positiveMasks.testBit j.val := by decide
def tree1 : Decision := (.branch 0 (.branch 4 (.branch 2 (.branch 1 (.branch 3 .yes (.branch 5 .no .yes)) (.branch 3 (.branch 5 .no .yes) .no)) .no) (.branch 1 (.branch 3 (.branch 5 .yes .no) .no) .no)) (.branch 4 .no (.branch 2 (.branch 1 (.branch 3 (.branch 5 .yes .no) .no) .no) .no)))
theorem treeGood1 : ∀ j : Fin 64, decisionBit tree1 j.val = hc1.positiveMasks.testBit j.val := by decide
def tree2 : Decision := (.branch 3 (.branch 0 (.branch 1 (.branch 4 .yes (.branch 2 .no (.branch 5 .yes .no))) (.branch 4 (.branch 2 (.branch 5 .no .yes) .no) .no)) (.branch 1 (.branch 4 (.branch 2 .no (.branch 5 .yes .no)) .no) .no)) .no)
theorem treeGood2 : ∀ j : Fin 64, decisionBit tree2 j.val = hc2.positiveMasks.testBit j.val := by decide
def tree3 : Decision := (.branch 3 (.branch 4 (.branch 5 (.branch 1 .yes (.branch 0 .no (.branch 2 .yes .no))) (.branch 2 .yes .no)) (.branch 5 (.branch 1 (.branch 0 .no (.branch 2 .yes .no)) .no) .no)) (.branch 4 (.branch 5 .no (.branch 1 (.branch 0 (.branch 2 .yes .no) .no) .no)) .no))
theorem treeGood3 : ∀ j : Fin 64, decisionBit tree3 j.val = hc3.positiveMasks.testBit j.val := by decide
def tree4 : Decision := (.branch 3 (.branch 4 (.branch 0 (.branch 5 .yes (.branch 1 .no (.branch 2 .yes .no))) .no) .no) (.branch 4 (.branch 5 (.branch 2 .yes .no) .no) (.branch 0 (.branch 5 (.branch 1 (.branch 2 .yes .no) .no) .no) .no)))
theorem treeGood4 : ∀ j : Fin 64, decisionBit tree4 j.val = hc4.positiveMasks.testBit j.val := by decide
def tree5 : Decision := (.branch 0 (.branch 1 (.branch 4 (.branch 5 .yes (.branch 2 (.branch 3 .no .yes) .no)) (.branch 5 (.branch 2 .no (.branch 3 .yes .no)) .no)) (.branch 4 (.branch 5 (.branch 2 (.branch 3 .no .yes) .no) .no) .no)) (.branch 1 (.branch 4 (.branch 5 (.branch 2 .no (.branch 3 .yes .no)) .no) .no) .no))
theorem treeGood5 : ∀ j : Fin 64, decisionBit tree5 j.val = hc5.positiveMasks.testBit j.val := by decide
def tree6 : Decision := (.branch 3 (.branch 4 (.branch 1 (.branch 5 (.branch 0 (.branch 2 .yes .no) .no) .no) (.branch 5 .yes (.branch 0 (.branch 2 .yes .no) .no))) .no) (.branch 4 (.branch 5 (.branch 2 .yes .no) .no) (.branch 1 (.branch 5 (.branch 0 (.branch 2 .yes .no) .no) .no) .no)))
theorem treeGood6 : ∀ j : Fin 64, decisionBit tree6 j.val = hc6.positiveMasks.testBit j.val := by decide
def tree7 : Decision := (.branch 0 (.branch 4 (.branch 5 .yes (.branch 1 (.branch 2 (.branch 3 .no .yes) .no) .no)) (.branch 5 (.branch 1 (.branch 2 .no (.branch 3 .yes .no)) .no) .no)) (.branch 4 (.branch 5 (.branch 1 .yes .no) .no) .no))
theorem treeGood7 : ∀ j : Fin 64, decisionBit tree7 j.val = hc7.positiveMasks.testBit j.val := by decide
def tree8 : Decision := (.branch 0 (.branch 4 (.branch 5 .yes (.branch 1 (.branch 2 (.branch 3 .no .yes) .no) .no)) (.branch 5 (.branch 1 (.branch 2 .no (.branch 3 .yes .no)) .no) .no)) (.branch 4 (.branch 5 (.branch 1 (.branch 2 (.branch 3 .no .yes) .yes) (.branch 2 .no (.branch 3 .no .yes))) .no) .no))
theorem treeGood8 : ∀ j : Fin 64, decisionBit tree8 j.val = hc8.positiveMasks.testBit j.val := by decide
def tree9 : Decision := (.branch 0 (.branch 5 (.branch 1 (.branch 2 (.branch 3 .yes (.branch 4 .yes .no)) (.branch 3 (.branch 4 .yes .no) .no)) .no) (.branch 2 (.branch 3 (.branch 4 .yes .no) .no) .no)) (.branch 5 .no (.branch 1 (.branch 2 (.branch 3 (.branch 4 .yes .no) .no) .no) .no)))
theorem treeGood9 : ∀ j : Fin 64, decisionBit tree9 j.val = hc9.positiveMasks.testBit j.val := by decide
def tree10 : Decision := (.branch 0 (.branch 4 (.branch 1 (.branch 2 (.branch 3 .yes (.branch 5 .no .yes)) (.branch 3 (.branch 5 .no .yes) .no)) .no) (.branch 2 (.branch 3 (.branch 5 .yes .no) .no) .no)) (.branch 4 .no (.branch 1 (.branch 2 (.branch 3 (.branch 5 .yes .no) .no) .no) .no)))
theorem treeGood10 : ∀ j : Fin 64, decisionBit tree10 j.val = hc10.positiveMasks.testBit j.val := by decide
def tree11 : Decision := (.branch 2 (.branch 0 (.branch 3 (.branch 4 .yes .no) (.branch 5 .no (.branch 1 (.branch 4 .yes .no) .no))) (.branch 3 (.branch 5 (.branch 1 .yes .no) (.branch 4 .yes .no)) .no)) (.branch 3 (.branch 5 (.branch 1 (.branch 4 .yes .no) .no) .no) .no))
theorem treeGood11 : ∀ j : Fin 64, decisionBit tree11 j.val = hc11.positiveMasks.testBit j.val := by decide
def tree12 : Decision := (.branch 1 (.branch 4 (.branch 5 .yes (.branch 0 .no (.branch 2 (.branch 3 .yes .no) .no))) (.branch 5 (.branch 0 (.branch 2 .no (.branch 3 .no .yes)) .no) .no)) (.branch 4 (.branch 5 (.branch 2 .no (.branch 3 .yes .no)) .no) .no))
theorem treeGood12 : ∀ j : Fin 64, decisionBit tree12 j.val = hc12.positiveMasks.testBit j.val := by decide
def tree13 : Decision := (.branch 0 (.branch 4 (.branch 5 .yes (.branch 2 (.branch 1 .no (.branch 3 .yes .no)) .no)) (.branch 5 (.branch 2 .no (.branch 1 (.branch 3 .no .yes) .no)) .no)) (.branch 4 (.branch 5 (.branch 2 (.branch 3 .no .yes) (.branch 1 .no .yes)) .no) .no))
theorem treeGood13 : ∀ j : Fin 64, decisionBit tree13 j.val = hc13.positiveMasks.testBit j.val := by decide
end HybridFiniteLift.HC.Vertical
