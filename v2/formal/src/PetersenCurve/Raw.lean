import PetersenCurve.Energy

namespace L128.PetersenCurve.Examples
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {n b : ℕ} {m L : ℝ}

def raw (n b : ℕ) (m : ℝ) : Label n → ℝ
  | .inl _ => m/2
  | .inr _ => 1/(b:ℝ)

def first (n : ℕ) : Set (Label n) := {v | Sum.isLeft v}

theorem mass_raw (he : L=n/(b:ℝ)) :
    (∑ i,raw n b m i)=2*m+6*L := by
  rw [mass]
  simp only [office,raw,load,north,south,above,below,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,he]
  ring

theorem first_raw : setMass (raw n b m) (first n)=2*m := by
  unfold setMass
  rw [Fintype.sum_sum_type]
  simp [first,raw]
  ring

theorem first_indep : IndependentSet (graph n b) (first n) := by
  rintro (a|a) (c|c) <;> simp [first,graph,edges]

theorem batch_cap {f : Fin n → ℝ} (hf : ∀ i, f i≤1/(b:ℝ)) (he : L=n/(b:ℝ)) :
    (∑ i,f i)≤L := by
  apply (sum_le_sum (s:=univ) (fun i _=>hf i)).trans_eq
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,he]
  ring

variable [NeZero n]

theorem second_raw (hb : b≤n) (hp : 0<b) (he : L=n/(b:ℝ)) :
    energy (graph n b) (restricted (raw n b m) (first n)ᶜ)=3*L := by
  rw [total]
  have C (i : Fin 3) : expense b (restricted (raw n b m) (first n)ᶜ) i=L := by
    unfold expense above below
    simpa [direct,reverse,office,first,restricted,raw,he] using link_cost hb hp
  simp [C]

theorem lower_raw (hb : b≤n) (hp : 0<b) (he : L=n/(b:ℝ))
    (hm : m=3*L-1) (hL : 1≤L)
    {f : Label n → ℝ} (hf : ∀ i,0≤f i ∧ f i≤raw n b m i)
    (hs : ∑ i,f i=2*m+1) : m≤energy (graph n b) f := by
  have H (i : Fin 4) : 0≤office f i ∧ office f i≤m/2 := hf _
  have K (j : Fin 3) (i : Fin n) : 0≤above f j i ∧ above f j i≤1/(b:ℝ) := hf _
  have T (j : Fin 3) (i : Fin n) : 0≤below f j i ∧ below f j i≤1/(b:ℝ) := hf _
  have S : (∑ i,office f i) ≤ 2*m := by
    apply (sum_le_sum (s:=univ) (fun i _=>(H i).2)).trans_eq
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  rw [mass] at hs
  rw [total]
  apply order_bound hm hL (sum_nonneg fun i _=>(H i).1) S
    (show (∑ i,load f i)=_ by linarith only [hs]) (tariffs H)
  intro j
  exact bill (sum_nonneg fun i _=>(K j i).1) (sum_nonneg fun i _=>(T j i).1)
    (batch_cap (fun i=>(K j i).2) he) (batch_cap (fun i=>(T j i).2) he)
    (opposed _ _) (link_nonneg (fun i=>(K j i).1) (fun i=>(T j i).1))
    (he.symm ▸ link_lower hb hp (fun i=>(K j i).2) (fun i=>(T j i).2))

end
end L128.PetersenCurve.Examples
#print axioms L128.PetersenCurve.Examples.lower_raw

