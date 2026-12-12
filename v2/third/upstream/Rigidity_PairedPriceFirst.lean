import Rigidity_PairedRelabel
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Tet45
open SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

def offerFirst : Fin 4→Fin 16→ℚ := ![![(1/6),(1/6),0,0,0,(1/6),0,0,0,0,0,0,0,0,0,0],![0,(1/6),(1/6),0,(1/6),0,0,0,0,0,0,0,0,0,0,0],![0,0,0,(1/6),0,0,0,0,0,0,0,0,(1/6),0,(1/6),0],![0,0,0,(1/6),0,0,0,0,0,0,0,0,(1/6),0,(1/6),0]]
def polarFirst : Fin 4→Fin 4→ℚ := ![![0,0,(1/36),(1/36)],![0,0,(1/36),(1/36)],![(1/36),(1/36),(1/18),(1/18)],![(1/36),(1/36),(1/18),(1/18)]]

theorem polar_First : (∀ k l,polarQ E (offerFirst k) (offerFirst l)=polarFirst k l) ∧
    (∀ k,(∑ j,offerFirst k j)=1/2) ∧ ∀ k j,0≤offerFirst k j := by decide +kernel

theorem price_First (q : V (Fin 4)) : energy (massMatrix E) (mix q (realCorners offerFirst))=(q 2/6+q 3/6)*(q 0/6+q 1/6+q 2/6+q 3/6) := by
  rw [mixture_energy E q offerFirst polarFirst polar_First.1]
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  change (((q 0*q 0*((0:ℚ):ℝ))+((q 0*q 1*((0:ℚ):ℝ))+((q 0*q 2*(((1/36):ℚ):ℝ))+(q 0*q 3*(((1/36):ℚ):ℝ)))))+(((q 1*q 0*((0:ℚ):ℝ))+((q 1*q 1*((0:ℚ):ℝ))+((q 1*q 2*(((1/36):ℚ):ℝ))+(q 1*q 3*(((1/36):ℚ):ℝ)))))+(((q 2*q 0*(((1/36):ℚ):ℝ))+((q 2*q 1*(((1/36):ℚ):ℝ))+((q 2*q 2*(((1/18):ℚ):ℝ))+(q 2*q 3*(((1/18):ℚ):ℝ)))))+((q 3*q 0*(((1/36):ℚ):ℝ))+((q 3*q 1*(((1/36):ℚ):ℝ))+((q 3*q 2*(((1/18):ℚ):ℝ))+(q 3*q 3*(((1/18):ℚ):ℝ))))))))/2=_
  push_cast;ring

end
end SparseHalfSuite.ChvatalModel.Supports.Tet45
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.polar_First
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.price_First
