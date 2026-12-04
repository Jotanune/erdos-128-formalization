import Main_CubicTrace
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem kernel_cost (A : M I) (tf : R4Sphere.TF A) (a : V I) (law : capacities a) (t θ : ℝ) :
    let d := row A a
    let k := average a d
    let m₂ := average a (fun i=>(d i)^2)
    let S := edgeMean A a (fun p=>d p.1*d p.2)
    let g v i := a i*(t+θ*centeredKernel A a v i)
    2*average a (fun v=>energy A (g v))=k*t^2+θ^2*(-k^3-3*(S-k*m₂)) := by
  intro d k m₂ S g
  let f v i := t+θ*centeredKernel A a v i
  let G (p : I×I) := average a (fun v=>centeredKernel A a v p.1*centeredKernel A a v p.2)
  have expense v : 2*energy A (g v)=edgeMean A a (fun p=>f v p.1*f v p.2) := by
    rw [edge_integral]
    change 2*(form A (g v) (g v)/2)=_;ring
  have product (p : I×I) : average a (fun v=>f v p.1*f v p.2)=t^2+θ^2*G p := by
    let l v := centeredKernel A a v p.1
    let r v := centeredKernel A a v p.2
    have line : (fun v=>f v p.1*f v p.2)=
        (fun _=>t^2)+(fun v=>(t*θ)*l v)+(fun v=>(t*θ)*r v)+(fun v=>θ^2*(l v*r v)) := by
      funext v;change (t+θ*l v)*(t+θ*r v)=_;dsimp;ring
    have zl : average a l=0 := (kernel_means A tf.symmetry a law p.1).2
    have zr : average a r=0 := (kernel_means A tf.symmetry a law p.2).2
    rw [line];simp only [map_add,avg_constant a law,avg_scale,zl,zr,mul_zero,add_zero];rfl
  have swapped := avg_swap a (fun p : I×I=>a p.1*a p.2*A p.1 p.2) (fun v p=>f v p.1*f v p.2)
  change average a (fun v=>edgeMean A a (fun p=>f v p.1*f v p.2))=edgeMean A a (fun p=>average a (fun v=>f v p.1*f v p.2)) at swapped
  rw [←avg_scale]
  simp_rw [expense]
  rw [swapped]
  simp_rw [product]
  change edgeMean A a ((fun _=>t^2)+(fun p=>θ^2*G p))=_
  rw [map_add,edge_constant,show edgeMean A a (fun p=>θ^2*G p)=θ^2*edgeMean A a G from (edgeMean A a).map_smul (θ^2) G]
  have trace : edgeMean A a G= -k^3-3*(S-k*m₂) := cubic_trace A tf a law
  rw [trace];change t^2*k+_=k*t^2+_;ring
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.kernel_cost
