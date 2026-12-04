import Rigidity_VegaUniform
import Main_RealCompletion
open Finset Filter Topology R3Spectral
namespace SparseHalfSuite.Graphon.Vega
open Minimum Regular DegreeReduction Cuts
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]

/-- Ordinary, even-order complete blow-ups of the core. The published
homomorphism theorem supplies precisely the finite subsets used here. -/
def OrdinaryCore (A : M K) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (φ : J→K), Even (Fintype.card J) →
    ∃ h : Finset J,2*h.card=Fintype.card J ∧ energy (fun i j=>A (φ i) (φ j)) (shore (uniform J) h)≤1/50

theorem clone_core (A : M K) (published : OrdinaryCore A) (p : K→ℕ)
    (has : ∃ i,0<p i) (ev : Even (∑ i,p i)) :
    beta A (fun i=>(p i:ℝ)/(∑ j,(p j:ℝ)))≤1/50 := by
  classical
  let J:=R4Sphere.Copies p
  let φ (j : J):=j.1
  obtain ⟨i0,p0⟩:=has
  letI : Nonempty J:=⟨⟨i0,⟨0,p0⟩⟩⟩
  have evenN : Even (Fintype.card J) := by simpa [J,R4Sphere.Copies,Fintype.card_sigma] using ev
  obtain ⟨h,hh,paid⟩:=published J φ evenN
  have half : shore (uniform J) h∈halves (uniform J) := by
    refine ⟨fun i=>by by_cases hi : i∈h <;> simp [shore,hi,uniform,orderR],?_⟩
    change (∑ i,if i∈h then uniform J i else 0)=1/2
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    change value (uniform J) h=1/2
    rw [uniform_value];unfold orderR
    apply (div_eq_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card J:ℝ)≠0)).mpr
    have d : 2*(h.card:ℝ)=(Fintype.card J:ℝ) := by exact_mod_cast hh
    linarith
  have bound := (beta_le (uniform_capacity (ι:=J)) half).trans paid
  have bill:=ParityModel.complete_pullback φ A (uniform_capacity (ι:=J))
  rw [copies_push] at bill
  exact bill ▸ bound

theorem published_core_transfer (A : M K) (sy : symm A) (entries : ∀ i j,A i j∈Set.Icc 0 1)
    (published : OrdinaryCore A) (w : V K) (hw : capacities w) : beta A w≤1/50 := by
  classical
  obtain ⟨p,hp,limit⟩:=R4Sphere.positiveRationalDensity w hw
  have witness : ∃ i,0<w i := by
    by_contra! h
    have z i:=le_antisymm (h i) (hw.1 i)
    have bad:=hw.2;simp [z] at bad
  obtain ⟨i0,_⟩:=witness
  let v n i:=(p n i:ℝ)/(∑ j,(p n j:ℝ))
  have den n : 0<∑ j,(p n j:ℝ) := lt_of_lt_of_le (by exact_mod_cast hp n i0)
    (single_le_sum (fun j _=>Nat.cast_nonneg (p n j)) (mem_univ i0))
  have law n : capacities (v n) := ⟨fun i=>div_nonneg (Nat.cast_nonneg _) (den n).le,by simp only [v,div_eq_mul_inv,←sum_mul,mul_inv_cancel₀ (den n).ne']⟩
  have finite n : beta A (v n)≤1/50 := by
    have b:=clone_core A published (fun i=>2*p n i) ⟨i0,Nat.mul_pos (by decide) (hp n i0)⟩
      (by rw [←mul_sum];exact even_two_mul _)
    have eq (i : K) : ((2*p n i:ℕ):ℝ)/(∑ j,((2*p n j:ℕ):ℝ))=v n i := by
      simp only [Nat.cast_mul,Nat.cast_ofNat,←mul_sum,v];ring
    simpa only [eq] using b
  let err n := (∑ i,|v n i-w i|)/4
  have tend : Tendsto err atTop (𝓝 0) := by
    have diff (i : K) := ((tendsto_pi_nhds.mp limit i).sub (tendsto_const_nhds (x:=w i))).abs
    simpa [err,v] using (tendsto_finset_sum univ (fun i _=>diff i)).div_const 4
  have point n : beta A w≤1/50+err n := by
    have h:=(neg_abs_le (beta A (v n)-beta A w)).trans' (neg_le_neg (beta_lipschitz sy
      (fun i j=>(entries i j).1) (fun i j=>(entries i j).2) (law n) hw))
    change -err n≤_ at h;linarith only [h,finite n]
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using (tendsto_const_nhds (x:=(1/50:ℝ))).add tend) point
/-- Ordinary core halves and the finite regulator data suffice for all real weights. -/
theorem published_vega (A : M K) (zone : K→Fin 3) (sy : symm A)
    (range : ∀ i j,A i j∈Set.Icc 0 1) (pure : ∀ i j,zone i=zone j → A i j=0)
    (u : V K) (P Q : Fin 3→ℝ) (x y ε : ℝ) (law : capacities (profile u P Q x y))
    (en : 0≤ε) (tiny : ε≤1/1000000) (d : ℕ) (order : 2≤d) (k : ℝ) (top : k≤9*(d:ℝ)-6)
    (Ω : V (Sites K)) (nn : ∀ i,0≤Ω i) (total : ∑ i,Ω i=3*k-1)
    (flat : ∀ i,0<profile u P Q x y i → row (matrix A zone) Ω i=k)
    (ex : ∀ i∈sixSites K,3*(d:ℝ)-4≤Ω i) (root : 0<Ω (.inr (.inr (.inr 0))))
    (low : ∀ i,0<Ω i → 1/3-ε≤row (matrix A zone) (profile u P Q x y) i)
    (high : ∀ i,0<Ω i → row (matrix A zone) (profile u P Q x y) i≤1/3+ε)
    (halves : OrdinaryCore A) :
    beta (matrix A zone) (profile u P Q x y)≤14752701683/750498000000  := by
  exact regularized_vega_bound A zone sy range pure u P Q x y ε law en tiny d order k top Ω nn total flat ex root low high
    (published_core_transfer A sy range halves)
end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.clone_core
#print axioms SparseHalfSuite.Graphon.Vega.published_core_transfer
#print axioms SparseHalfSuite.Graphon.Vega.published_vega
