import Main_AngularMoment
import Main_ControlExtremaHundreds
import Main_PolicyHybridWalk
import Main_SphericalHalf
import Main_VegaDegreeCriterion
import R4_SphereContinuity
set_option pp.fullNames true
set_option pp.universes false
#eval IO.println "TYPE R4Sphere.bclnv_spherical_bound"
#check @R4Sphere.bclnv_spherical_bound
#print axioms R4Sphere.bclnv_spherical_bound
#eval IO.println "TYPE R4Sphere.ccz_spherical_bound"
#check @R4Sphere.ccz_spherical_bound
#print axioms R4Sphere.ccz_spherical_bound
#eval IO.println "TYPE R4Sphere.sphereFromUnweighted"
#check @R4Sphere.sphereFromUnweighted
#print axioms R4Sphere.sphereFromUnweighted
#eval IO.println "TYPE SparseHalfSuite.ControlExtrema.higman_sims_hundred"
#check @SparseHalfSuite.ControlExtrema.higman_sims_hundred
#print axioms SparseHalfSuite.ControlExtrema.higman_sims_hundred
#eval IO.println "TYPE SparseHalfSuite.ControlExtrema.wagner_hundred"
#check @SparseHalfSuite.ControlExtrema.wagner_hundred
#print axioms SparseHalfSuite.ControlExtrema.wagner_hundred
#eval IO.println "TYPE SparseHalfSuite.ReplayBounds.hybrid_cost"
#check @SparseHalfSuite.ReplayBounds.hybrid_cost
#print axioms SparseHalfSuite.ReplayBounds.hybrid_cost
#eval IO.println "TYPE SparseHalfSuite.SignLaw.cubic_window"
#check @SparseHalfSuite.SignLaw.cubic_window
#print axioms SparseHalfSuite.SignLaw.cubic_window
#eval IO.println "TYPE SparseHalfSuite.SphericalHalf.floor"
#check @SparseHalfSuite.SphericalHalf.floor
#print axioms SparseHalfSuite.SphericalHalf.floor
#eval IO.println "TYPE SparseHalfSuite.VegaDegree.minimum_degree_sparse"
#check @SparseHalfSuite.VegaDegree.minimum_degree_sparse
#print axioms SparseHalfSuite.VegaDegree.minimum_degree_sparse
