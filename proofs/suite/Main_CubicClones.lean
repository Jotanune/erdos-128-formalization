import Main_CubicPartitions
import Main_DensityClones
open Finset Filter Topology R3Spectral R4Sphere
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section

/-- An ordinary balanced k-partition on a sufficiently large graph of divisible order. -/
def DiscreteParts (k : ℕ) (C : ℝ) : Prop :=
  ∃ n0 : ℕ,∀ (J : Type) [Fintype J] [DecidableEq J] (A : M J),TF A →
    n0≤Fintype.card J → k∣Fintype.card J → ∃ col : J→Fin k,
    (∀ s,(∑ i,(if col i=s then (1:ℝ) else 0))=(Fintype.card J:ℝ)/k) ∧
    (∑ s,energy A (fun i=>if col i=s then 1 else 0))≤C*(Fintype.card J:ℝ)^2

variable {I : Type} [Fintype I] [DecidableEq I]

theorem integer_parts (A : M I) (tf : TF A) (p : I→ℕ) (someP : ∃ i,0<p i) {k : ℕ} (kp : 0<k)
    {C : ℝ} (input : DiscreteParts k C) : Parts A (fun i=>(p i:ℝ)/(∑ j,(p j:ℝ))) k C := by
  classical
  obtain ⟨i0,p0⟩ := someP
  obtain ⟨n0,partition⟩ := input
  let l := k*(n0+1)
  let P i := l*p i
  let N : ℝ := ∑ i,(P i:ℝ)
  have ln : n0+1≤l := by dsimp [l];simpa only [one_mul] using Nat.mul_le_mul_right (n0+1) (show 1≤k from kp)
  have lp : 0<l := by omega
  have size : n0≤Fintype.card (Copies P) := by
    simp only [Copies,Fintype.card_sigma,Fintype.card_fin]
    have h : l≤P i0 := by dsimp [P];simpa only [mul_one] using Nat.mul_le_mul_left l (show 1≤p i0 from p0)
    exact (show n0≤P i0 by omega).trans (single_le_sum (fun j _=>Nat.zero_le (P j)) (mem_univ i0))
  have divides : k∣Fintype.card (Copies P) := by
    simp only [Copies,Fintype.card_sigma,Fintype.card_fin,P,l,←mul_sum,mul_assoc]
    exact dvd_mul_right _ _
  have card : (Fintype.card (Copies P):ℝ)=N := by simp [Copies,Fintype.card_sigma,N]
  have den : 0<∑ j,(p j:ℝ) := lt_of_lt_of_le (by exact_mod_cast p0) (single_le_sum (fun j _=>Nat.cast_nonneg (p j)) (mem_univ i0))
  have npos : 0<N := lt_of_lt_of_le (show 0<(P i0:ℝ) by dsimp [P];positivity)
    (single_le_sum (fun j _=>Nat.cast_nonneg (P j)) (mem_univ i0))
  have norm i : N⁻¹*(P i:ℝ)=(p i:ℝ)/(∑ j,(p j:ℝ)) := by
    dsimp [N,P];push_cast;rw [←mul_sum,mul_inv_rev]
    have nz : (l:ℝ)≠0 := by positivity
    field_simp [nz,den.ne'];ring
  obtain ⟨col,mass,bill⟩ := partition _ (blow A P) (blowTF tf P) size divides
  let b s (i : I) := ∑ j : Fin (P i),if col ⟨i,j⟩=s then (1:ℝ) else 0
  let f s (i : I) := N⁻¹*b s i
  have total i : (∑ s,b s i)=(P i:ℝ) := by
    dsimp [b];rw [sum_comm];simp
  have part s : (∑ i,b s i)=N/k := by
    have m := mass s
    rw [card] at m
    simpa only [Copies,Fintype.sum_sigma] using m
  have en s : energy (blow A P) (fun i=>if col i=s then 1 else 0)=energy A (b s) := by
    unfold energy R4Rounding.cost;rw [blowForm]
  simp_rw [en] at bill;rw [card] at bill
  refine ⟨f,fun s i=>mul_nonneg (inv_nonneg.mpr npos.le) (sum_nonneg (fun j _=>by split <;> norm_num)),?_,?_,?_⟩
  · intro i;dsimp only [f];rw [←mul_sum,total,norm]
  · intro s;dsimp only [f];rw [←mul_sum,part];field_simp
  · have eq s : energy A (f s)=N⁻¹^2*energy A (b s) := R4Rounding.costScale A (b s) N⁻¹
    simp_rw [eq];rw [←mul_sum]
    calc _ ≤ N⁻¹^2*(C*N^2) := mul_le_mul_of_nonneg_left bill (sq_nonneg _)
         _ = C := by field_simp

theorem weighted_parts (A : M I) (tf : TF A) (a : V I) (law : capacities a) {k : ℕ} (kp : 0<k)
    {C : ℝ} (input : DiscreteParts k C) : Parts A a k C := by
  obtain ⟨p,hp,limit⟩ := positiveRationalDensity a law
  have site : Nonempty I := by
    by_contra! h
    letI : IsEmpty I := ⟨fun i=>h ⟨i⟩⟩
    have bad := law.2;simp at bad
  obtain ⟨i0⟩ := site
  let v (n : ℕ) (i : I) := (p n i:ℝ)/(∑ j,(p n j:ℝ))
  have den n : 0<∑ j,(p n j:ℝ) := lt_of_lt_of_le (by exact_mod_cast hp n i0)
    (single_le_sum (fun j _=>Nat.cast_nonneg (p n j)) (mem_univ i0))
  have cap n : capacities (v n) := ⟨fun i=>div_nonneg (Nat.cast_nonneg _) (den n).le,by simp only [v,div_eq_mul_inv,←sum_mul,mul_inv_cancel₀ (den n).ne']⟩
  exact parts_limit A a v cap limit (fun n=>integer_parts A tf (p n) ⟨i0,hp n i0⟩ kp input)
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.integer_parts
#print axioms SparseHalfSuite.CubicLaw.weighted_parts
