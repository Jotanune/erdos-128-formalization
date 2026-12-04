import Main_ColoredMarkedMass
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section
variable {I : Type} [Fintype I]

def pairSite (f : V (I×I)) (g : V I) (z : Fin 6→I) := f (z 0,z 1)*g (z 2)
theorem pair_site_mean (w : V I) (hw : capacities w) (f : V (I×I)) (g : V I) :
    average (sample w 6) (pairSite f g)=average (productLaw w w) f*average w g := by
  let e (p : I×I):=g p.1
  have eg : average (productLaw w w) e=average w g := by
    rw [product_average];simp only [e,avg_constant w hw]
  have step:=triple_factor w f e (fun _=>1)
  simpa only [pairSite,e,mul_one,avg_constant _ (product_probability hw hw),eg] using step

def cubicTest (other : Bool) (inner cross : V (I×I)) (Y K : V I) (T : ℝ) : V (Fin 6→I) :=
  let Z := fun p : I×I=>K p.1*K p.2
  (fun t=>(1/2:ℝ)*(pairSite inner (if other then Y-K else Y) t))+
    (fun t=>(if other then (0:ℝ) else 1/2)*pairSite cross K t)+
    (fun t=>(163/4000:ℝ)*pairSite Z K t)-
    (fun t=>T*pairSite (fun _=>1) Y t)

theorem cubic_test_mean (w : V I) (hw : capacities w) (other : Bool) (inner cross : V (I×I)) (Y K : V I) (T : ℝ) :
    let π:=productLaw w w
    let y:=average w Y
    let k:=average w K
    average (sample w 6) (cubicTest other inner cross Y K T) =
      (average π inner/2)*(if other then y-k else y)+(if other then 0 else average π cross/2)*k+
      (163/4000)*k^3-T*y := by
  intro π y k
  unfold cubicTest
  rw [map_sub,map_add,map_add]
  simp only [avg_scale,pair_site_mean w hw,product_separable,avg_constant _ (product_probability hw hw)]
  cases other <;> simp only [Bool.false_eq_true,ite_true,ite_false,map_sub] <;> dsimp only [π,y,k] <;> ring
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.pair_site_mean
#print axioms SparseHalfSuite.ColoredCuts.cubic_test_mean
