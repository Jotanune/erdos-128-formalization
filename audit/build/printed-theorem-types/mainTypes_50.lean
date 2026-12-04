import HalfStability
import Main_CycleBarrier
import Main_DensityWindowComplete
import Main_SphericalExactExamples
import R4_IterBarrier
set_option pp.fullNames true
set_option pp.universes false
#eval IO.println "TYPE R4Iter.walk00"
#check @R4Iter.walk00
#print axioms R4Iter.walk00
#eval IO.println "TYPE R4Iter.walk01"
#check @R4Iter.walk01
#print axioms R4Iter.walk01
#eval IO.println "TYPE R4Iter.walk02"
#check @R4Iter.walk02
#print axioms R4Iter.walk02
#eval IO.println "TYPE SparseHalfSuite.Cycle.unbounded"
#check @SparseHalfSuite.Cycle.unbounded
#print axioms SparseHalfSuite.Cycle.unbounded
#eval IO.println "TYPE SparseHalfSuite.DensityWindow.density_seven_twenty_fifths"
#check @SparseHalfSuite.DensityWindow.density_seven_twenty_fifths
#print axioms SparseHalfSuite.DensityWindow.density_seven_twenty_fifths
#eval IO.println "TYPE SparseHalfSuite.DensityWindow.density_thirteen_fiftieths"
#check @SparseHalfSuite.DensityWindow.density_thirteen_fiftieths
#print axioms SparseHalfSuite.DensityWindow.density_thirteen_fiftieths
#eval IO.println "TYPE SparseHalfSuite.SphericalExact.clebsch_exact"
#check @SparseHalfSuite.SphericalExact.clebsch_exact
#print axioms SparseHalfSuite.SphericalExact.clebsch_exact
#eval IO.println "TYPE SparseHalfSuite.SphericalExact.higman_sims_exact"
#check @SparseHalfSuite.SphericalExact.higman_sims_exact
#print axioms SparseHalfSuite.SphericalExact.higman_sims_exact
#eval IO.println "TYPE SparseHalfSuite.beta_lipschitz"
#check @SparseHalfSuite.beta_lipschitz
#print axioms SparseHalfSuite.beta_lipschitz
