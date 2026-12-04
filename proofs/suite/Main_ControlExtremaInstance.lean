import Main_ControlExtremaEnergy
open Finset R3Spectral
namespace SparseHalfSuite.ControlExtrema
variable {k : ℕ}

def checkedPivot (a : Fin k→Fin k→ℕ) (u : Fin k→ℕ) (ordering : Fin k→List (Fin k))
    (n need : ℕ) (j : Fin k) : Bool :=
  decide (Orders (ordering j++[j]) ∧ (∀ i∈ordering j,i≠j)) &&
  search a (fun i=>2*u i) j need (fun _=>0) 0 n (ordering j)

def parameters (a : Fin k→Fin k→ℕ) (u x : Fin k→ℕ) (n need : ℕ) : Bool :=
  decide ((∀ i j,a i j=a j i) ∧ (∀ i,a i i=0) ∧ (∑ i,u i)=n ∧ 0<n ∧
          (∀ i,x i≤2*u i) ∧ (∑ i,x i)=n ∧ (∑ i,∑ j,a i j*x i*x j)=2*need)

theorem upper {a : Fin k→Fin k→ℕ} {u x : Fin k→ℕ} {n need : ℕ} (param : parameters a u x n need=true) :
    beta (fun i j=>(a i j:ℝ)) (weights u n)≤(need:ℝ)/(4*(n:ℝ)^2) := by
  simp only [parameters,decide_eq_true_eq] at param
  obtain ⟨_,_,size,pos,cap,mass,bill⟩:=param
  let f : V (Fin k):=fun i=>(x i:ℝ)/(2*(n:ℝ))
  have np : 0<(n:ℝ):=by exact_mod_cast pos
  have law : f∈halves (weights u n):=by
    constructor
    · intro i
      constructor
      · dsimp [f];positivity
      · have uc : (x i:ℝ)≤2*u i:=by exact_mod_cast cap i
        dsimp [f,weights];apply (div_le_div_iff₀ (by positivity) np).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr uc) np.le]
    · have eq : (∑ i,(x i:ℝ))=n:=by exact_mod_cast mass
      simp only [f,div_eq_mul_inv,←sum_mul,eq];field_simp;ring
  have B : (∑ i,∑ j,(a i j:ℝ)*x i*x j)=2*(need:ℝ):=by exact_mod_cast bill
  have price : energy (fun i j=>(a i j:ℝ)) f=(need:ℝ)/(4*(n:ℝ)^2) := by
    unfold energy R4Rounding.cost form row
    simp only [Finset.mul_sum]
    apply (eq_div_iff (by positivity)).mpr
    rw [div_mul_eq_mul_div,div_eq_iff (by norm_num),Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    calc
      _=∑ i,∑ j,(a i j:ℝ)*x i*x j := by
        apply sum_congr rfl;intro i _
        apply sum_congr rfl;intro j _
        dsimp [f];field_simp;ring
      _=_:= by linarith only [B]
  exact (beta_le (normalized size pos) law).trans_eq price

theorem exact_value [NeZero k] {a : Fin k→Fin k→ℕ} {u x : Fin k→ℕ} {n need : ℕ}
    (ordering : Fin k→List (Fin k)) (param : parameters a u x n need=true)
    (checks : ∀ i,checkedPivot a u ordering n need i=true) :
    beta (fun i j=>(a i j:ℝ)) (weights u n)=(need:ℝ)/(4*(n:ℝ)^2) := by
  have h:=param
  simp only [parameters,decide_eq_true_eq] at h
  apply le_antisymm (upper param)
  apply lower h.1 h.2.1 h.2.2.1 h.2.2.2.1 ordering
  intro i
  have ok:=checks i
  simp only [checkedPivot,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

end SparseHalfSuite.ControlExtrema
#print axioms SparseHalfSuite.ControlExtrema.upper
#print axioms SparseHalfSuite.ControlExtrema.exact_value
