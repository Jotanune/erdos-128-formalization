import Main_DensityFusionPack
import Main_CubicUniversal

open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- Insert an independent piece without changing the total edge bill. -/
theorem insert_empty_piece (A : M I) (a b : V I) {k : ℕ} {t C : ℝ}
    (b0 : ∀ i,0≤b i) (bm : (∑ i,b i)=t) (zero : energy A b=0)
    (part : Packing A (fun i=>a i-b i) k t C) : Packing A a (k+1) t C := by
  obtain ⟨g,nn,tot,mass,bill⟩ := part
  let f : Fin (k+1)→V I := Fin.cons b g
  refine ⟨f,?_,?_,?_,?_⟩
  · intro j;refine Fin.cases b0 (fun s=>nn s) j
  · intro i
    rw [Fin.sum_univ_succ];change b i+(∑ s,g s i)=a i;rw [tot];ring
  · intro j;exact Fin.cases bm mass j
  · rw [Fin.sum_univ_succ];change energy A b+(∑ s,energy A (g s))≤C
    simpa [zero] using bill

/-- Removal stops as soon as every neighbourhood has mass at most the desired
piece. At that point the twice-counted internal energy is at most total mass times t. -/
theorem peel_to_degree (A : M I) (tf : R4Sphere.TF A) {t c : ℝ} (tp : 0<t) (base : 1/4≤c)
    (stop : ∀ (k : ℕ),2≤k → ∀ a : V I,(∀ i,0≤a i) → (∑ i,a i)=k*t →
      energy A a≤k*t^2/2 → Packing A a k t (c*t^2))
    (k : ℕ) (kp : 0<k) (a : V I) (nn : ∀ i,0≤a i) (mass : (∑ i,a i)=k*t) :
    Packing A a k t (c*t^2) := by
  classical
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases small : k=0
    · subst k
      have mass1 : (∑ i,a i)=t := by simpa using mass
      have mantel := Deletion.mantel_weighted A tf a nn
      rw [mass1] at mantel
      refine ⟨fun _=>a,fun _=>nn,fun i=>by simp,fun _=>mass1,?_⟩
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.zero_add,one_nsmul]
      nlinarith only [mantel,mul_le_mul_of_nonneg_right base (sq_nonneg t)]
    by_cases low : ∀ i,row A a i≤t
    · apply stop (k+1) (by omega) a nn mass
      have bill := Finset.sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (low i) (nn i))
      rw [←sum_mul,mass] at bill
      change (∑ i,a i*row A a i)/2≤_
      nlinarith only [bill]
    push_neg at low
    obtain ⟨v,hv⟩ := low
    let d := row A a v
    have dp : 0<d := tp.trans hv
    let b i := (t/d)*neighborMass A a v i
    have rat : 0≤t/d ∧ t/d≤1 := ⟨div_nonneg tp.le dp.le,(div_le_one dp).mpr hv.le⟩
    have bound i : 0≤b i ∧ b i≤a i := by
      have nb : 0≤neighborMass A a v i ∧ neighborMass A a v i≤a i := by
        rcases tf.entries v i with edge|edge <;> simp [neighborMass,edge,nn i]
      exact ⟨mul_nonneg rat.1 nb.1,(mul_le_of_le_one_left nb.1 rat.2).trans nb.2⟩
    have bm : (∑ i,b i)=t := by dsimp only [b];rw [←mul_sum];exact div_mul_cancel₀ _ dp.ne'
    have zero : energy A b=0 := by
      have eq : energy A b=(t/d)^2*energy A (neighborMass A a v) := R4Rounding.costScale A _ _
      rw [eq,neighbor_zero A tf,mul_zero]
    apply insert_empty_piece A a b (fun i=>(bound i).1) bm zero
    apply ih (by omega) _ (fun i=>sub_nonneg.mpr (bound i).2)
    rw [sum_sub_distrib,mass,bm];push_cast;ring

/-- Equal proportional pieces suffice for the initial coefficient 1/2. -/
theorem initial_packing (A : M I) (tf : R4Sphere.TF A) (k : ℕ) (kp : 0<k) (a : V I)
    {t : ℝ} (tp : 0<t) (nn : ∀ i,0≤a i) (mass : (∑ i,a i)=k*t) :
    Packing A a k t ((1/2)*t^2) := by
  classical
  apply peel_to_degree A tf tp (by norm_num) _ k kp a nn mass
  intro m hm b b0 mb hJ
  have pm : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  let f (_ : Fin m) (i : I) := (m:ℝ)⁻¹*b i
  have paid (s : Fin m) : energy A (f s)=(m:ℝ)⁻¹^2*energy A b := R4Rounding.costScale A _ _
  refine ⟨f,fun s i=>mul_nonneg (inv_nonneg.mpr pm.le) (b0 i),?_,?_,?_⟩
  · intro i;simp [f,←mul_assoc,pm.ne']
  · intro s;dsimp only [f];rw [←mul_sum,mb];field_simp
  · simp only [paid,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc
      _ = energy A b/m := by field_simp;ring
      _ ≤ _ := (div_le_iff₀ pm).mpr (by linarith only [hJ])

end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.insert_empty_piece
#print axioms SparseHalfSuite.CubicLaw.peel_to_degree
#print axioms SparseHalfSuite.CubicLaw.initial_packing
