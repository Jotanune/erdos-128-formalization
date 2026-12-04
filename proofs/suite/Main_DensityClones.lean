import Main_PureCut
open Finset Filter Topology R3Spectral R4Sphere R4Rounding
namespace SparseHalfSuite.Cuts
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Unweighted cut input restricted by the ordinary edge density of the same graph. -/
def DensityCut (guard : Set ℝ) (c : ℝ) : Prop := ∃ n0 : ℕ,∀ (I : Type) [Fintype I] [DecidableEq I]
    (A : M I), TF A → n0≤Fintype.card I →
    2*cost A (fun _=>1)/(Fintype.card I:ℝ)^2 ∈ guard →
    ∃ k : I → Bool,cost A (fun i=>if k i then 1 else 0)+cost A (fun i=>if k i then 0 else 1)≤c*(Fintype.card I)^2

theorem integer_density_cut (A : M ι) (tf : TF A) (c : ℝ) {guard : Set ℝ} (ext : DensityCut guard c)
    (p : ι → ℕ) (someP : ∃ i,0<p i) (band : 2*cost A (fun i=>(p i:ℝ)/(∑ j,(p j:ℝ))) ∈ guard) :
    HasSplit A c (fun i=>(p i:ℝ)/(∑ j,(p j:ℝ))) := by
  classical
  obtain ⟨i0,hi⟩:=someP
  obtain ⟨n0,bcl⟩:=ext
  let l:=n0+1
  let P:=fun i=>l*p i
  let N:ℝ:=∑ i,(P i:ℝ)
  have size : n0≤Fintype.card (Copies P):=by
    simp only [Copies,Fintype.card_sigma,Fintype.card_fin]
    have h : n0≤P i0:= by dsimp [P,l];nlinarith only [hi,Nat.zero_le n0,Nat.zero_le (p i0-1),Nat.mul_le_mul_left (n0+1) (show 1≤p i0 by omega)]
    exact h.trans (Finset.single_le_sum (fun j _=>Nat.zero_le (P j)) (Finset.mem_univ _))
  have card : (Fintype.card (Copies P):ℝ)=N:=by simp [Copies,Fintype.card_sigma,N]
  have N0 : 0<N:=lt_of_lt_of_le (show 0<(P i0:ℝ) by dsimp [P,l];positivity) (Finset.single_le_sum (fun j _=>Nat.cast_nonneg (P j)) (Finset.mem_univ _))
  have eq (i) : (p i:ℝ)/(∑ j,(p j:ℝ))=N⁻¹*(P i:ℝ):=by
    dsimp [N,P];push_cast;rw [←Finset.mul_sum,mul_inv_rev]
    have hl : (l:ℝ)≠0:=by dsimp [l];positivity
    have ht : 0<(∑ j,(p j:ℝ)):=lt_of_lt_of_le (by exact_mod_cast hi) (Finset.single_le_sum (fun j _=>Nat.cast_nonneg (p j)) (Finset.mem_univ i0))
    field_simp [hl,ht.ne'];ring
  have raw : cost (blow A P) (fun _=>1)=cost A (fun i=>(P i:ℝ)) := by
    unfold cost;rw [blowForm];simp
  have dens : 2*cost (blow A P) (fun _=>1)/(Fintype.card (Copies P):ℝ)^2 ∈ guard := by
    have same : (fun i=>(p i:ℝ)/(∑ j,(p j:ℝ)))=(fun i=>N⁻¹*(P i:ℝ)) := funext eq
    rw [same,costScale] at band
    rw [raw,card]
    convert band using 1;ring
  obtain ⟨k,cheap⟩:=bcl _ (blow A P) (blowTF tf P) size dens
  let s : V ι:=fun i=>∑ j,(if k ⟨i,j⟩ then (1:ℝ) else 0)
  let t : V ι:=fun i=>∑ j,(if k ⟨i,j⟩ then (0:ℝ) else 1)
  have s0 (i) : 0≤s i:=Finset.sum_nonneg fun j _=>by split <;> norm_num
  have t0 (i) : 0≤t i:=Finset.sum_nonneg fun j _=>by split <;> norm_num
  have st (i) : s i+t i=(P i:ℝ):=by
    unfold s t;rw [←Finset.sum_add_distrib]
    have one (j : Fin (P i)) : (if k ⟨i,j⟩ then (1:ℝ) else 0)+(if k ⟨i,j⟩ then 0 else 1)=1 := by split <;> simp_all
    simp_rw [one];simp
  have E : cost A s+cost A t≤c*N^2:=by
    unfold cost at cheap ⊢
    rw [blowForm,blowForm,card] at cheap
    exact cheap
  refine ⟨fun i=>N⁻¹*s i,fun i=>?_,?_⟩
  · change 0≤N⁻¹*s i ∧ N⁻¹*s i≤(p i:ℝ)/(∑ j,(p j:ℝ))
    rw [eq];exact ⟨mul_nonneg (inv_nonneg.mpr N0.le) (s0 i),
      mul_le_mul_of_nonneg_left (by linarith only [st i,t0 i]) (inv_nonneg.mpr N0.le)⟩
  · have comp (i) : (p i:ℝ)/(∑ j,(p j:ℝ))-N⁻¹*s i=N⁻¹*t i:=by rw [eq,←mul_sub,←st];ring
    simp_rw [comp,costScale,←mul_add]
    calc
      _ ≤ N⁻¹^2*(c*N^2) := mul_le_mul_of_nonneg_left E (sq_nonneg _)
      _ = _ := by field_simp

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.integer_density_cut
