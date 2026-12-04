import Uniform_Halves
open Finset R3Spectral
namespace SparseHalfSuite.FiniteCheck
open Regular
/-- All strings of n digits strictly below k, with their original vertex order. -/
def vectors (k : ℕ) : (n : ℕ) → List (Fin n → ℕ)
  | 0 => [Fin.elim0]
  | n+1 => (List.range k).flatMap fun a=>(vectors k n).map (fun t=>Fin.cases a t)

theorem vectors_complete {k n : ℕ} (f : Fin n → ℕ) (h : ∀ i,f i<k) : f ∈ vectors k n := by
  induction n with
  | zero =>
    simp [vectors]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0,List.mem_range.mpr (h 0),List.mem_map.mpr ⟨fun i=>f i.succ,ih _ (fun i=>h i.succ),?_⟩⟩
    funext i; exact Fin.cases rfl (fun _=>rfl) i

def bill {n : ℕ} (adj : Fin n → Fin n → Bool) (r : Fin n → ℕ) :=
  ∑ i, ∑ j, if adj i j then r i * r j else 0
def check (n k scale lower : ℕ) (adj : Fin n → Fin n → Bool) : Bool :=
  (vectors k n).all fun v=>
    let r := fun i=>scale*v i
    (∑ i,r i) != n || decide (lower ≤ bill adj r)

theorem check_sound {n k scale lower : ℕ} (adj : Fin n → Fin n → Bool)
    (ok : check n k scale lower adj=true) (v : Fin n→ℕ) (h : ∀ i,v i<k)
    (q : (∑ i,scale*v i)=n) : lower ≤ bill adj (fun i=>scale*v i) := by
  have hh := List.all_eq_true.mp ok v (vectors_complete v h)
  simpa [q] using hh

noncomputable section
def realMatrix {n : ℕ} (adj : Fin n→Fin n→Bool) : M (Fin n) :=
  fun i j=>if adj i j then 1 else 0

theorem quota_cost {n : ℕ} [NeZero n] (adj : Fin n→Fin n→Bool) (r : Fin n→ℕ) :
    energy (realMatrix adj) (fun i=>(r i:ℝ)/(2*(n:ℝ))) =
      (bill adj r:ℝ)/(8*(n:ℝ)^2) := by
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold energy R4Rounding.cost form row bill
  push_cast
  apply (eq_div_iff (by positivity)).mpr
  rw [div_mul_eq_mul_div,div_eq_iff (by norm_num),Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases a : adj i j
  · simp [realMatrix,a];field_simp;ring
  · simp [realMatrix,a]

theorem even_digits {n : ℕ} (even : Even n) (r : Fin n → ℕ)
    (cap : ∀ i,r i≤2) (mass : (∑ i,r i)=n) (one : ∀ i j,r i=1 → r j=1 → i=j) :
    ∀ i,r i = 2*(r i/2) := by
  classical
  intro i
  by_contra h
  have hi : r i=1 := by have := cap i;omega
  let full := univ.filter (fun j=>r j=2)
  have f (j : Fin n) : r j=(if j∈full then 2 else 0)+(if j=i then 1 else 0) := by
    by_cases same : j=i
    · subst j;simp [full,hi]
    · have h1 : r j≠1 := fun hh=>same (one j i hh hi)
      have := cap j
      have hh : r j=0 ∨ r j=2 := by omega
      rcases hh with hh|hh <;> simp [full,same,hh]
  have z := Finset.sum_congr (s₁:=univ) rfl (fun j _=>f j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
    Finset.sum_const,Finset.sum_ite_eq',Finset.mem_univ,if_true,nsmul_eq_mul] at z
  obtain ⟨b,hb⟩ := even
  change (∑ j,r j)=full.card*2+1 at z
  omega

theorem certified_lower {n : ℕ} [NeZero n] (adj : Fin n→Fin n→Bool)
    (sy : ∀ i j,adj i j=adj j i) (di : ∀ i,adj i i=false) {l : ℕ}
    (odd_or_even : check n 3 1 l adj=true ∨ Even n ∧ check n 2 2 l adj=true) :
    (l:ℝ)/(8*(n:ℝ)^2) ≤ beta (realMatrix adj) (uniform (Fin n)) := by
  have hs : symm (realMatrix adj) := fun i j=>by simp [realMatrix,sy i j]
  have hd : ∀ i,realMatrix adj i i=0 := fun i=>by simp [realMatrix,di]
  have nn : ∀ i j,0≤realMatrix adj i j := fun i j=>by dsimp [realMatrix];split <;> norm_num
  obtain ⟨r,cap,mass,one,ef⟩ := lattice_optimum hs hd nn
  rw [Fintype.card_fin] at mass
  simp only [orderR,Fintype.card_fin] at ef
  have bound : l ≤ bill adj r := by
    rcases odd_or_even with odd|⟨ev,ok⟩
    · simpa using check_sound adj odd r (fun i=>Nat.lt_succ_of_le (cap i)) (by simpa using mass)
    · let v := fun i=>r i/2
      have dig := even_digits ev r cap mass one
      have ident : (fun i=>2*v i)=r := funext (fun i=>(dig i).symm)
      have h := check_sound adj ok v (fun i=>by dsimp [v];have := cap i;omega)
        (show (∑ i,2*v i)=n by simpa only [ident] using mass)
      rwa [ident] at h
  rw [ef,quota_cost]
  exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)

theorem certified_upper {n : ℕ} [NeZero n] (adj : Fin n→Fin n→Bool) (r : Fin n→ℕ)
    (cap : ∀ i,r i≤2) (q : (∑ i,r i)=n) : beta (realMatrix adj) (uniform (Fin n))
    ≤ (bill adj r:ℝ)/(8*(n:ℝ)^2) := by
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [←quota_cost]
  apply beta_le uniform_capacity
  refine ⟨fun i=>⟨by positivity,?_⟩,?_⟩
  · simp only [uniform, orderR,Fintype.card_fin]
    apply (div_le_div_iff₀ (by positivity) hn).mpr
    have le : (r i:ℝ)≤2 := by exact_mod_cast cap i
    nlinarith only [mul_le_mul_of_nonneg_right le hn.le]
  · have total : (∑ i,(r i:ℝ))=(n:ℝ) := by exact_mod_cast q
    simp only [div_eq_mul_inv,←Finset.sum_mul,total];field_simp;ring

end
end SparseHalfSuite.FiniteCheck
#print axioms SparseHalfSuite.FiniteCheck.vectors_complete
#print axioms SparseHalfSuite.FiniteCheck.check_sound
#print axioms SparseHalfSuite.FiniteCheck.quota_cost
#print axioms SparseHalfSuite.FiniteCheck.even_digits
#print axioms SparseHalfSuite.FiniteCheck.certified_lower
#print axioms SparseHalfSuite.FiniteCheck.certified_upper
