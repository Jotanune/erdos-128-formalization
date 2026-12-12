import Cayley_Bisection
import HalfExtremes
open Finset R3Spectral
namespace SparseHalfSuite.Regular
noncomputable section
variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]

theorem lattice_optimum {A : M ι} (hs : symm A) (diag : ∀ i,A i i=0)
    (h0 : ∀ i j,0≤A i j) :
    ∃ r : ι → ℕ, (∀ i,r i≤2) ∧ (∑ i,r i)=Fintype.card ι ∧
      (∀ i j,r i=1 → r j=1 → i=j) ∧
      beta A (uniform ι)=energy A (fun i=>(r i : ℝ)/(2*orderR ι)) := by
  classical
  have n0 : 0<orderR ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨f,hf,ef,one⟩ := extreme_optimum hs diag h0 (uniform_capacity (ι:=ι))
  let p := partialSites (uniform ι) f
  change p.card ≤ 1 at one
  let full := univ.filter (fun i=> f i=uniform ι i)
  let r := fun i=>if i∈full then 2 else if i∈p then 1 else 0
  have poscap (i : ι) : 0<uniform ι i := by dsimp [uniform];positivity
  have sat (i : ι) (h : i∉p) : f i=0 ∨ f i=uniform ι i := by
    by_cases zero : f i=0
    · exact Or.inl zero
    · right; by_contra ne
      exact h (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hf.1 i).1 (Ne.symm zero),
        lt_of_le_of_ne (hf.1 i).2 ne⟩)
  have scalar (i : ι) : (r i : ℝ)=2*orderR ι*f i := by
    by_cases fi : i∈full
    · have eq := (mem_filter.mp fi).2
      simp only [r,if_pos fi,eq,uniform]
      push_cast;field_simp
    by_cases pi : i∈p
    · have all j (hj : j≠i) : j∉p := by
        intro h
        have hmin := Finset.one_lt_card.mpr ⟨i,pi,j,h,Ne.symm hj⟩
        omega
      have decomposition j : f j=(if j∈full then 1/orderR ι else 0) +
                                  (if j=i then f i else 0) := by
        by_cases same : j=i
        · subst j;simp [fi]
        · rcases sat j (all j same) with hz|hh
          · have nf : j∉full := by
              intro jf
              have both := (mem_filter.mp jf).2
              linarith [poscap j]
            simp [nf,same,hz]
          · have jf : j∈full := mem_filter.mpr ⟨mem_univ _,hh⟩
            simp [jf,same,hh,uniform]
      have quota := hf.2
      conv_lhs at quota => arg 2;ext j;rw [decomposition j]
      simp only [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at quota
      have sumE : 2*orderR ι*f i=orderR ι-2*(full.card:ℝ) := by
        field_simp [n0.ne'] at quota
        nlinarith
      have hp := (mem_filter.mp pi).2
      have cap := (lt_div_iff₀ n0).mp hp.2
      have lo : (2*(full.card:ℝ)) < orderR ι := by nlinarith only [sumE,mul_pos n0 hp.1]
      have hi : orderR ι < 2*(full.card:ℝ)+2 := by nlinarith only [sumE,cap]
      have lo' : 2*full.card<Fintype.card ι := by exact_mod_cast lo
      have hi' : Fintype.card ι<2*full.card+2 := by exact_mod_cast hi
      have ne : Fintype.card ι=2*full.card+1 := by omega
      have nreal : orderR ι=2*(full.card:ℝ)+1 := by exact_mod_cast ne
      simp [r,fi,pi];linarith
    · rcases sat i pi with z|a
      · simp [r,fi,pi,z]
      · exact False.elim (fi (mem_filter.mpr ⟨mem_univ _,a⟩))
  have mass := Finset.sum_congr (s₁:=univ) rfl (fun i _=>scalar i)
  rw [← Finset.mul_sum,hf.2] at mass
  have quota : ∑ i,(r i:ℝ)=orderR ι := by linarith
  have r1 {i : ι} (h : r i=1) : i∈p := by
    by_contra hp
    by_cases he : i∈full <;> simp [r,hp,he] at h
  refine ⟨r,fun i=>by dsimp [r];split_ifs <;> decide,by exact_mod_cast quota,?_,?_⟩
  · intro i j hi hj
    by_contra ne
    have := Finset.one_lt_card.mpr ⟨i,r1 hi,j,r1 hj,ne⟩
    omega
  · rw [←ef]
    congr 1
    funext i
    exact (eq_div_iff (by positivity : 2*orderR ι≠0)).mpr (by linarith only [scalar i])
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.lattice_optimum
