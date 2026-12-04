import Main_OptimalFace
import Main_RegionalExclusions
import R2_Barriers
import R4_RepairedCheck
set_option pp.fullNames true
set_option pp.universes false
#eval IO.println "TYPE R2Data.martingale_fails"
#check @R2Data.martingale_fails
#print axioms R2Data.martingale_fails
#eval IO.println "TYPE R4.repaired"
#check @R4.repaired
#print axioms R4.repaired
#eval IO.println "TYPE SparseHalfSuite.TraceCut.sufficient_budgets"
#check @SparseHalfSuite.TraceCut.sufficient_budgets
#print axioms SparseHalfSuite.TraceCut.sufficient_budgets
#eval IO.println "TYPE SparseHalfSuite.optimal_half_convex_hull"
#check @SparseHalfSuite.optimal_half_convex_hull
#print axioms SparseHalfSuite.optimal_half_convex_hull
