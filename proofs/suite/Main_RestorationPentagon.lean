import Main_RestorationScale
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section

def cyclicBill (x : Fin 5→ℚ) : ℚ := x 0*x 1+x 1*x 2+x 2*x 3+x 3*x 4+x 4*x 0

/-- Each column is a half of the uniform pentagon. The two orientations
use the same residual optimizer and the same rational upper bound. -/
theorem pentagon_restoration_control :
    let h : Fin 5→ℚ := ![3/20,0,3/20,0,0]
    let k : Fin 5→ℚ := ![0,3/20,0,3/20,0]
    let a (t : ℚ) : Fin 5→ℚ := ![0,t/5,0,0,1/5]
    let f (t : ℚ) (v : Fin 5→ℚ) (i : Fin 5) := a t i+(1-2*t/3)*v i
    let U : ℚ := 168237/20000000
    let c (t : ℚ) (v : Fin 5→ℚ) := cyclicBill (f t v)+(1-2*t/3)^2*(U-cyclicBill v)
    cyclicBill h=0 ∧ cyclicBill k=0 ∧
    (∀ i,0≤f (1/2) k i ∧ f (1/2) k i≤1/5) ∧ (∑ i,f (1/2) k i)=1/2 ∧
    cyclicBill (f (1/2) k)=1/50 ∧ cyclicBill (f (1/2) h)=1/25 ∧
    c 0 h=768237/20000000 ∧ c 0 k=768237/20000000 ∧
    c (1/2) h=218693/5000000 ∧ c (1/2) k=118693/5000000 ∧
    c 0 h-c (1/2) k=58693/4000000 := by decide +kernel
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.pentagon_restoration_control
