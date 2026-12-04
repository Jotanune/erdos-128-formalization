import Cayley_Regular
open Finset R3Spectral
namespace SparseHalfSuite.Regular
noncomputable section
variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem centered_half {f : V ι} (hf : f ∈ halves (uniform ι)) :
    let n := orderR ι
    let y := fun i=>2*n*f i-1
    (∑ i,y i)=0 ∧ (∀ i,-1≤y i ∧ y i≤1) ∧ f = fun i=>(1+y i)/(2*n) := by
  have hn : 0<orderR ι := by exact_mod_cast Fintype.card_pos
  dsimp only
  constructor
  · rw [Finset.sum_sub_distrib,← Finset.mul_sum,hf.2];simp [orderR];ring
  constructor
  · intro i
    have cap := (hf.1 i).2
    change f i≤1/orderR ι at cap
    have ub := (le_div_iff₀ hn).mp cap
    exact ⟨by nlinarith only [mul_nonneg hn.le (hf.1 i).1],by nlinarith only [ub]⟩
  · funext i;field_simp

omit [Nonempty ι] in
theorem balanced_eigen {A : M ι} (hs : symm A) {d ev : ℝ} (hd : ev≠d)
    (reg : ∀ i,row A (fun _=>1) i=d) {y : V ι} (eig : ∀ i,row A y i=ev*y i) :
    ∑ i,y i=0 := by
  have e := form_symm hs (fun _=>1) y
  simp only [form,eig,reg,one_mul,← Finset.mul_sum,←Finset.sum_mul] at e
  have h : (ev-d)*(∑ i,y i)=0 := by linarith only [e]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hd)

theorem bisection {A : M ι} (hs : symm A) {d ev : ℝ} (dd : 0≤d) (neg : ev<0)
    (reg : ∀ i,row A (fun _=>1) i=d)
    (ps : PSD (diagShift A (fun _=>ev))) :
    let n := orderR ι
    (d+ev)/(8*n) ≤ beta A (uniform ι) ∧
    (beta A (uniform ι)=(d+ev)/(8*n) ↔
      ∃ y : V ι,(∀ i,y i=1 ∨ y i= -1) ∧ ∀ i,row A y i=ev*y i) := by
  classical
  have hn : 0<orderR ι := by exact_mod_cast Fintype.card_pos
  dsimp only
  obtain ⟨f,hf,ef,_⟩ := optimum A (uniform_capacity (ι:=ι))
  let n := orderR ι
  let y := fun i=>2*n*f i-1
  obtain ⟨bal,box,fy⟩ := centered_half hf
  have en : energy A f=d/(8*n)+form A y y/(8*n^2) := by
    exact (congrArg (energy A) fy).trans (corner_energy hs reg bal)
  obtain ⟨low,extreme⟩ := cube_lower neg ps y box
  have pos : 0<8*n^2 := by dsimp [n];positivity
  have difference (v : ℝ) : d/(8*n)+v/(8*n^2)-(d+ev)/(8*n) = (v-ev*n)/(8*n^2) := by
    dsimp [n];field_simp;ring
  have gap := difference (form A y y)
  have lower : (d+ev)/(8*n)≤beta A (uniform ι) := by
    have := div_nonneg (sub_nonneg.mpr low) pos.le
    linarith only [this,en,ef,gap]
  refine ⟨lower,?_,?_⟩
  · intro eq
    have z : (form A y y-ev*n)/(8*n^2)=0 := by linarith only [eq,en,ef,gap]
    have z' := (div_eq_zero_iff.mp z).resolve_right pos.ne'
    obtain ⟨ray,signs⟩ := extreme (sub_eq_zero.mp z')
    exact ⟨y,signs,(spectral_equality hs ps y).mp ray⟩
  · rintro ⟨z,signs,eig⟩
    have mean := balanced_eigen hs (show ev≠d by linarith) reg eig
    let g := fun i=>(1+z i)/(2*n)
    have gh : g ∈ halves (uniform ι) := by
      refine ⟨fun i=>?_,?_⟩
      · rcases signs i with h|h
        · have g1 : g i = 1/orderR ι := by dsimp [g,n];rw [h];field_simp;ring
          rw [g1];exact ⟨div_nonneg zero_le_one hn.le,le_rfl⟩
        · have g0 : g i=0 := by simp [g,h]
          rw [g0];exact ⟨le_rfl,div_nonneg zero_le_one hn.le⟩
      · simp [g,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib,mean,n,orderR]
    have sq i : (z i)^2=1 := by rcases signs i with h|h <;> rw [h] <;> norm_num
    have ray := (spectral_equality hs ps z).mpr eig
    simp only [sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at ray
    have ge := corner_energy hs reg mean
    change energy A g = d/(8*n)+form A z z/(8*n^2) at ge
    have zz : form A z z=ev*n := ray
    have exact_g : energy A g=(d+ev)/(8*n) := by
      rw [ge,zz]; dsimp [n];field_simp;ring
    exact le_antisymm ((beta_le uniform_capacity gh).trans_eq exact_g) lower

omit [Nonempty ι] [DecidableEq ι] in
theorem equitable {A : M ι} {d ev : ℝ} (reg : ∀ i,row A (fun _=>1) i=d)
    {z : V ι} (sign : ∀ i,z i=1 ∨ z i= -1) (eig : ∀ i,row A z i=ev*z i) (i : ι) :
    (∑ j, if z j=z i then A i j else 0)=(d+ev)/2 := by
  have localEq (j : ι) : 2*(if z j=z i then A i j else 0)= A i j + z i*(A i j*z j) := by
    rcases sign i with a|a <;> rcases sign j with b|b <;> rw [a,b] <;> norm_num <;> ring
  have all := Finset.sum_congr (s₁:=univ) rfl (fun j _=>localEq j)
  simp only [←Finset.mul_sum, Finset.sum_add_distrib] at all
  have degree := reg i
  simp only [row,mul_one] at degree
  rw [degree,show (∑ j,A i j*z j)=ev*z i from eig i] at all
  rcases sign i with h|h <;> rw [h] at all ⊢ <;> linarith
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.centered_half
#print axioms SparseHalfSuite.Regular.balanced_eigen
#print axioms SparseHalfSuite.Regular.bisection
#print axioms SparseHalfSuite.Regular.equitable
