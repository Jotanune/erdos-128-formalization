import Main_MarkedMass
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open PentagonGluing
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Crossing probability on a fixed pair of endpoints after averaging the two independent marks.
The entry and the two colors come from the same incidence table. -/
theorem crossing_probability (R : X→Y→Bool) (π : V X) (p : capacities π)
    (ν δ : V Y) (d : capacities δ) :
    let S i j := signedBit (R i j)
    let K := gram π S
    let h j := average π (fun i=>S i j)
    let m i := average ν (S i)
    let mass := average π (fun a=>average ν (fun j=>bit (R a j)))
    average (productLaw π δ) (fun z=>average (productLaw π ν) (fun e=>
      bit (R e.1 e.2)*((1+markSign R z (.inl e.1)*markSign R z (.inr e.2))/2)))=
      mass/2-(average δ (fun u=>average ν (fun j=>(K u j)^2))+
        average δ (fun u=>average π (fun a=>m a*S a u*h u)))/4 := by
  intro S K h m mass
  have item (b : X) (u : Y) (e : X) (j : Y) :
      bit (R e j)*((1+markSign R (b,u) (.inl e)*markSign R (b,u) (.inr j))/2)=
      (1+S e j)/2*((1-S b j*S b u*S e u)/2) := by
    dsimp [markSign,S,signedBit];ring
  let F (b : X) (u : Y) (e : X) (j : Y) := (1+S e j)/2*((1-S b j*S b u*S e u)/2)
  have changeOrder :
      average π (fun b=>average δ (fun u=>average π (fun e=>average ν (fun j=>F b u e j))))=
      average δ (fun u=>average ν (fun j=>average π (fun b=>average π (fun e=>F b u e j)))) := by
    rw [avg_swap π δ];congr 1;funext u
    simp_rw [fun b=>avg_swap π ν (F b u)];rw [avg_swap π ν]
  have term (u j : Y) : average π (fun b=>average π (fun e=>F b u e j))=(1+h j-K u j*(h u+K u j))/4 := crossing_at π p S u j
  have hmass (j : Y) : 1+h j=2*average π (fun e=>bit (R e j)) := by
    have eq : (fun e=>S e j)=(fun e=>2*bit (R e j))-(fun _ : X=>(1:ℝ)) := by funext e;rfl
    change 1+average π (fun e=>S e j)=_
    rw [eq,map_sub,avg_scale,avg_constant π p];ring
  have separate (u j : Y) : (1+h j-K u j*(h u+K u j))/4=
      (1/2)*average π (fun e=>bit (R e j))-(1/4)*(K u j)^2-(h u/4)*K u j := by rw [hmass];ring
  have mean {J : Type} [Fintype J] (w : V J) (f g : V J) :
      average w (fun x=>f x-g x)=average w f-average w g := (average w).map_sub _ _
  have bill u : average ν (fun j=>(1+h j-K u j*(h u+K u j))/4)=
      mass/2-(1/4)*average ν (fun j=>(K u j)^2)-(1/4)*average π (fun a=>m a*S a u*h u) := by
    simp_rw [separate,mean,avg_scale]
    have b := bias_average π ν S u
    change average ν (K u)=_ at b;rw [b,avg_swap ν π]
    have eq : (fun a=>m a*S a u*h u)=(fun a=>h u*(S a u*m a)) := by funext a;ring
    rw [eq,avg_scale];dsimp only [mass,m];ring
  simp_rw [product_average,item]
  change average π (fun b=>average δ (fun u=>average π (fun e=>average ν (fun j=>F b u e j))))=_
  rw [changeOrder];simp_rw [term,bill,mean,avg_constant δ d,avg_scale];ring

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.crossing_probability
