import Rigidity_TetraRational
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Tetra
noncomputable section
variable {I : Type} [Fintype I]

def realCorners (v : Fin 4→I→ℚ) (k : Fin 4) (i : I) : ℝ := v k i
theorem physical_mix (q : V (Fin 4)) (prob : capacities q) (w : Fin 4→V I)
    (column : ∀ k,capacities (w k)) : capacities (mix q w) := by
  constructor
  · intro j;exact sum_nonneg (fun k _=>mul_nonneg (prob.1 k) ((column k).1 j))
  · unfold mix;rw [Finset.sum_comm];simp_rw [←mul_sum,fun k=>(column k).2,mul_one];exact prob.2

theorem mixture_energy (E : I→I→Bool) (q : V (Fin 4)) (h : Fin 4→I→ℚ)
    (V : Fin 4→Fin 4→ℚ) (values : ∀ k l,polarQ E (h k) (h l)=V k l) :
    energy (massMatrix E) (mix q (realCorners h))=(∑ k,∑ l,q k*q l*(V k l:ℝ))/2 := by
  change form _ _ _/2=_;rw [form_mix]
  have entry (k l : Fin 4) : form (massMatrix E) (realCorners h k) (realCorners h l)=(V k l:ℝ) := by
    exact (cast_polar E _ _).symm.trans (congrArg (fun z : ℚ=>(z:ℝ)) (values k l))
  simp_rw [entry]

theorem sorted_price (x y z r : ℝ) (x0 : 0≤x) (y0 : 0≤y) (z0 : 0≤z) (r0 : 0≤r)
    (sum : x+y+z+r=1/6) (yx : y≤x) (rz : r≤z) :
    min ((z+r)/6) (y*(x+y)+2*(x+y)*(z+r)+r*(z+r))≤17/864 := by
  by_cases small : z+r≤17/144
  · exact (min_le_left _ _).trans (by linarith only [small])
  · have cut : 0≤(z+r-17/144)*(z+r+17/144-1/6) := by apply mul_nonneg <;> linarith only [small]
    have diff:=(add_nonneg (mul_nonneg (add_nonneg x0 y0) (sub_nonneg.mpr yx))
      (mul_nonneg (add_nonneg z0 r0) (sub_nonneg.mpr rz)))
    have eq:=(congrArg (fun h : ℝ=>h*(x+y-z-r)) sum)
    have eq2:=(congrArg (fun h : ℝ=>h*(x+y+z+r)) sum)
    exact (min_le_right _ _).trans (by dsimp only at eq eq2;nlinarith only [diff,cut,eq,eq2,sum])
end
end SparseHalfSuite.ChvatalModel.Tetra
#print axioms SparseHalfSuite.ChvatalModel.Tetra.physical_mix
#print axioms SparseHalfSuite.ChvatalModel.Tetra.mixture_energy
#print axioms SparseHalfSuite.ChvatalModel.Tetra.sorted_price
