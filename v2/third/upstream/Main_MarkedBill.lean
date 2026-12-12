import Main_MarkedCost
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open PentagonGluing

noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A reference colors adjacent endpoints alike only when it misses both. -/
theorem inside_mark_charge (P : X→X→Bool) (R : X→Y→Bool) (π : V X) (δ : V Y)
    (triangle : ∀ i j,P i j=true → ∀ u,¬(R i u=true ∧ R j u=true)) :
    average δ (fun u=>charge π π (fun i j=>bit (P i j)) (fun i=>signedBit (R i u)) (fun i=>signedBit (R i u))) =
      pairSum π (fun i j=>bit (P i j)*average δ (fun u=>bit (!(R i u) && !(R j u)))) := by
  let e (z : X×X) (u : Y) := bit (P z.1 z.2)*bit (!(R z.1 u) && !(R z.2 u))
  have edge i j u : bit (P i j)*((1+signedBit (R i u)*signedBit (R j u))/2)=e (i,j) u := by
    cases a : P i j with
    | false => simp [a,bit,e]
    | true =>
      have d := triangle i j a u
      cases h : R i u <;> cases k : R j u <;> norm_num [e,a,h,k,bit,signedBit] at d ⊢
  have one u : charge π π (fun i j=>bit (P i j)) (fun i=>signedBit (R i u)) (fun i=>signedBit (R i u))=
      average (productLaw π π) (fun z=>e z u) := by
    rw [product_average];unfold charge;simp_rw [edge]
  simp_rw [one];rw [avg_swap]
  change average (productLaw π π) (fun z=>average δ (fun u=>bit (P z.1 z.2)*bit (!(R z.1 u) && !(R z.2 u))))=_
  simp_rw [avg_scale];rfl

/-- Decomposition of the random cost for the same two marks on the same triangle-free cut.
The distribution of the large-shore mark can in particular be biased by its degree. -/
theorem marked_cost (P : X→X→Bool) (Q : Y→Y→Bool) (R : X→Y→Bool) (π : V X) (ν δ : V Y)
    (p : capacities π) (d : capacities δ) (x y : ℝ)
    (small : ∀ i j,P i j=true → ∀ u,¬(R i u=true ∧ R j u=true))
    (large : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true)) :
    let S i j := signedBit (R i j)
    let K := gram π S
    let h j := average π (fun a=>S a j)
    let m i := average ν (S i)
    let L := average π (fun a=>average ν (fun j=>bit (R a j)))
    let Ax := pairSum π (fun i j=>bit (P i j)*average δ (fun u=>bit (!(R i u) && !(R j u))))
    let By := pairSum ν (fun i j=>bit (Q i j)*average π (fun a=>neither R a i j))
    let A := blockGraph (fun i j=>bit (P i j)) (fun i j=>bit (Q i j)) (fun i j=>bit (R i j))
    average (productLaw π δ) (fun z=>signedCost A (mixedMass x y π ν) (markSign R z)) =
      x^2/2*Ax+y^2/2*By+x*y*(L/2-(average δ (fun u=>average ν (fun j=>(K u j)^2))+
        average δ (fun u=>average π (fun a=>m a*S a u*h u)))/4) := by
  intro S K h m L Ax By A
  let F u := charge π π (fun i j=>bit (P i j)) (fun i=>S i u) (fun i=>S i u)
  let G b := charge ν ν (fun i j=>bit (Q i j)) (S b) (S b)
  let H (z : X×Y) := average (productLaw π ν) (fun e=>
    bit (R e.1 e.2)*((1+markSign R z (.inl e.1)*markSign R z (.inr e.2))/2))
  have first : average δ F=Ax := inside_mark_charge P R π δ small
  have second : average π G=By := inside_mark_charge Q (fun i a=>R a i) ν π large
  have cross := crossing_probability R π p ν δ d
  change average (productLaw π δ) H=_ at cross
  have point (z : X×Y) : signedCost A (mixedMass x y π ν) (markSign R z)=
      x^2/2*F z.2+y^2/2*G z.1+x*y*H z := by
    have unit : (S z.1 z.2)^2=1 := by cases e : R z.1 z.2 <;> norm_num [S,signedBit,bit,e]
    have flip : charge π π (fun i j=>bit (P i j)) (fun a=> -S z.1 z.2*S a z.2) (fun a=> -S z.1 z.2*S a z.2)=F z.2 := by
      unfold F charge;congr 1;funext i;congr 1;funext j
      have prod : -S z.1 z.2*S i z.2*(-S z.1 z.2*S j z.2)=S i z.2*S j z.2 := by linear_combination S i z.2*S j z.2*unit
      rw [prod]
    dsimp only [A,markSign];rw [signed_block_bill]
    change x^2/2*charge π π _ _ _+y^2/2*G z.1+x*y*charge π ν _ _ _=_
    rw [flip];unfold H;rw [product_average];rfl
  simp_rw [point]
  have add {I : Type} [Fintype I] (w : V I) (f g : V I) :
      average w (fun i=>f i+g i)=average w f+average w g := (average w).map_add _ _
  simp_rw [add,avg_scale]
  rw [cross]
  have fmean : average (productLaw π δ) (fun z=>F z.2)=Ax := by
    rw [product_average];change average π (fun _=>average δ F)=_;rw [first,avg_constant π p]
  have gmean : average (productLaw π δ) (fun z=>G z.1)=By := by
    rw [product_average];simp_rw [avg_constant δ d];exact second
  rw [fmean,gmean]

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.inside_mark_charge
#print axioms SparseHalfSuite.Cuts.marked_cost

