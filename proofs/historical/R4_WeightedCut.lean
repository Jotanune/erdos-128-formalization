import R4_PhysicalCut
import R4_SphereContinuity
open Finset Filter Topology R3Spectral R4Sphere
namespace R4Rounding
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Inputs from BCL are for sufficiently large order. Here the cut sides
are complementary 0/1 indicators on the unweighted graph. -/
def LargeCut (c : ℝ) : Prop := ∃ n0 : ℕ,∀ (I : Type) [Fintype I] [DecidableEq I]
    (A : M I), TF A → n0≤Fintype.card I →
    ∃ k : I → Bool,cost A (fun i=>if k i then 1 else 0)+cost A (fun i=>if k i then 0 else 1)≤c*(Fintype.card I)^2

def HasSplit (A : M ι) (c : ℝ) (w : V ι) := ∃ s : V ι,(∀ i,0≤s i ∧ s i≤w i) ∧
  cost A s+cost A (fun i=>w i-s i)≤c
theorem costScale (A : M ι) (s : V ι) (k : ℝ) : cost A (fun i=>k*s i)=k^2*cost A s := by
  unfold cost form row
  have E : (∑ i,k*s i*∑ j,A i j*(k*s j))=k^2*(∑ i,s i*∑ j,A i j*s j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;ring
  rw [E];ring

theorem integerSplit (A : M ι) (tf : TF A) (c : ℝ) (ext : LargeCut c) (p : ι → ℕ)
    (someP : ∃ i,0<p i) : HasSplit A c (fun i=>(p i:ℝ)/(∑ j,(p j:ℝ))) := by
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
  obtain ⟨k,cheap⟩:=bcl _ (blow A P) (blowTF tf P) size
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
  have eq (i) : (p i:ℝ)/(∑ j,(p j:ℝ))=N⁻¹*(P i:ℝ):=by
    dsimp [N,P];push_cast;rw [←Finset.mul_sum,mul_inv_rev]
    have hl : (l:ℝ)≠0:=by dsimp [l];positivity
    have ht : 0<(∑ j,(p j:ℝ)):=lt_of_lt_of_le (by exact_mod_cast hi) (Finset.single_le_sum (fun j _=>Nat.cast_nonneg (p j)) (Finset.mem_univ i0))
    field_simp [hl,ht.ne'] <;> ring
  refine ⟨fun i=>N⁻¹*s i,fun i=>?_,?_⟩
  · change 0≤N⁻¹*s i ∧ N⁻¹*s i≤(p i:ℝ)/(∑ j,(p j:ℝ))
    rw [eq];exact ⟨mul_nonneg (inv_nonneg.mpr N0.le) (s0 i),
      mul_le_mul_of_nonneg_left (by linarith only [st i,t0 i]) (inv_nonneg.mpr N0.le)⟩
  · have comp (i) : (p i:ℝ)/(∑ j,(p j:ℝ))-N⁻¹*s i=N⁻¹*t i:=by rw [eq,←mul_sub,←st];ring
    simp_rw [comp,costScale,←mul_add]
    calc
      _ ≤ N⁻¹^2*(c*N^2) := mul_le_mul_of_nonneg_left E (sq_nonneg _)
      _ = _ := by field_simp

theorem realSplit (A : M ι) (tf : TF A) (c : ℝ) (ext : LargeCut c) (w : V ι)
    (hw : w∈stdSimplex ℝ ι) : HasSplit A c w := by
  classical
  obtain ⟨p,hp,limit⟩:=positiveRationalDensity w hw
  have someSite : ∃ i,0<w i:=by
    by_contra! h
    have z : ∀ i,w i=0:=fun i=>le_antisymm (h i) (hw.1 i)
    have :=hw.2;simp [z] at this
  obtain ⟨i0,_⟩:=someSite
  let K : Set (V ι):=Set.Icc (fun _=>0) (fun _=>1)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let D : Set (V ι × V ι):={u | (∀ i,u.2 i≤u.1 i) ∧ cost A u.2 + cost A (fun i=>u.1 i-u.2 i)≤c}
  have closed : IsClosed D:=by
    have eq : D=(⋂ i,{u : V ι × V ι| u.2 i≤u.1 i}) ∩ {u | cost A u.2+cost A (fun i=>u.1 i-u.2 i)≤c}:=by ext;simp [D]
    rw [eq];apply IsClosed.inter
    · apply isClosed_iInter;intro i;apply isClosed_le <;> fun_prop
    · unfold cost form row;apply isClosed_le <;> fun_prop
  let F:= (fun u : V ι × K=>(u.1,u.2.val)) ⁻¹' D
  have hf : IsClosed F:=closed.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hz:=isClosedMap_fst_of_compactSpace _ hf
  have near (n : ℕ) : (fun i=>(p n i:ℝ)/(∑ j,(p n j:ℝ)))∈Prod.fst '' F:=by
    obtain ⟨s,box,cheap⟩:=integerSplit A tf c ext (p n) ⟨i0,hp n i0⟩
    have cap (i) : (p n i:ℝ)/(∑ j,(p n j:ℝ))≤1 := (div_le_one (lt_of_lt_of_le (by exact_mod_cast hp n i0) (Finset.single_le_sum (fun j _=>Nat.cast_nonneg (p n j)) (Finset.mem_univ i0)))).mpr (Finset.single_le_sum (fun j _=>Nat.cast_nonneg (p n j)) (Finset.mem_univ _))
    exact ⟨(_,⟨s,fun i=>(box i).1,fun i=>(box i).2.trans (cap i)⟩),⟨fun i=>(box i).2,cheap⟩,rfl⟩
  obtain ⟨⟨_,s⟩,⟨bound,cheap⟩,rfl⟩:=hz.mem_of_tendsto limit (Filter.Eventually.of_forall near)
  exact ⟨s.val,fun i=>⟨s.property.1 i,bound i⟩,cheap⟩
theorem windowFromBCL (A : M ι) (tf : TF A) (ext : LargeCut (2/47)) (w : V ι)
    (hw : w∈stdSimplex ℝ ι) :
    ∃ f : V ι,(∑ i,f i)=1/2 ∧ (∀ i,0≤f i ∧ f i≤w i) ∧
      (2*cost A w≤256/1000 → cost A f<3/125) ∧
      (2*cost A w≤266/1000 → cost A f<489/20000) := by
  obtain ⟨s,box,cheap⟩:=realSplit A tf _ ext w hw
  let t : V ι:=fun i=>w i-s i
  have st : (fun i=>s i+t i)=w:=by funext i;dsimp [t];ring
  have ts : (fun i=>t i+s i)=w:=by funext i;dsimp [t];ring
  have quota : (∑ i,s i)+(∑ i,t i)=1:=by rw [←Finset.sum_add_distrib];exact st ▸ hw.2
  have s0 (i) := (box i).1
  have t0 (i) : 0≤t i:=sub_nonneg.mpr (box i).2
  by_cases order : (∑ i,t i)≤∑ i,s i
  · have H:=usingBCLCut A tf.symmetry s t ((∑ i,s i)-(∑ i,t i)) s0 t0 (sub_nonneg.mpr order) (by linarith only [quota]) (by linarith only [quota]) cheap
    simpa only [st,congrFun st] using H
  · have H:=usingBCLCut A tf.symmetry t s ((∑ i,t i)-(∑ i,s i)) t0 s0 (sub_nonneg.mpr (le_of_not_ge order)) (by linarith only [quota]) (by linarith only [quota]) (by simpa only [add_comm (cost A t)] using cheap)
    simpa only [ts,congrFun ts] using H
#print axioms windowFromBCL
#print axioms realSplit
end
end R4Rounding
