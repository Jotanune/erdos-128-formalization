import Main_PivotDiagonal
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem single_negative {n : ℕ} (p : V (Fin n)) (count : ((List.ofFn p).filter (·<0)).length=1) :
    ∃! i,p i<0 := by
  induction n with
  | zero=>simp at count
  | succ n ih=>
    rw [List.ofFn_succ] at count
    by_cases first : p 0<0
    · have hlen : ((List.ofFn (fun j : Fin n=>p j.succ)).filter (·<0)).length=0 := by
        simpa [first] using count
      refine ⟨0,first,fun i h=>?_⟩
      refine Fin.cases (fun _=>rfl) (fun k hk=>?_) i h
      have inside : p k.succ∈List.ofFn (fun j : Fin n=>p j.succ) := List.mem_ofFn.mpr ⟨k,rfl⟩
      have no : (List.ofFn (fun j : Fin n=>p j.succ)).filter (·<0)=[] := List.length_eq_zero_iff.mp hlen
      have bad : p k.succ∈(List.ofFn (fun j : Fin n=>p j.succ)).filter (·<0) := List.mem_filter.mpr ⟨inside,by simpa using hk⟩;rw [no] at bad;exact False.elim (List.not_mem_nil bad)
    · have tail : ((List.ofFn (fun j : Fin n=>p j.succ)).filter (·<0)).length=1 := by simpa [first] using count
      obtain ⟨k,neg,one⟩ := ih _ tail
      refine ⟨k.succ,neg,fun i=>?_⟩
      refine Fin.cases (fun z=>False.elim (first z)) (fun l h=>congrArg Fin.succ (one l h)) i

/-- A successful call on a real symmetric input exhibits a negative direction and
a codimension-one subspace on which the form is positive definite. -/
theorem one_negative_inertia (M : SpectralReplay.Mat) (A : ℕ→ℕ→ℝ) (sy : ∀ i j,A i j=A j i)
    (square : Square M M.size) (data : ∀ i<M.size,∀ j<M.size,Encloses (SpectralReplay.atM M i j) (A i j))
    (ok : SpectralReplay.oneNegative M=true) :
    let Q := squareForm (localMatrix M.size 0 A)
    ∃ l : V (Fin M.size)→ₗ[ℝ]ℝ, (∃ x,Q x<0) ∧ (∀ x,l x=0 → x≠0 → 0<Q x) := by
  intro Q
  obtain ⟨nz,count⟩ := one_negative_sound M A square data ok
  let d := diagonals M.size 0 A
  obtain ⟨k,neg,unique⟩ := single_negative d (by simpa [d,diagonal_list] using count)
  obtain ⟨e,price⟩ := diagonalize M.size 0 A sy nz
  let l := (LinearMap.proj k : V (Fin M.size)→ₗ[ℝ]ℝ).comp e.toLinearMap
  have pos (i : Fin M.size) (different : i≠k) : 0<d i := by
    have non := nz _ ((diagonal_list M.size 0 A) ▸ List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact lt_of_le_of_ne (le_of_not_gt (fun z=>different (unique i z))) (Ne.symm non)
  refine ⟨l,?_,?_⟩
  · let axis (i : Fin M.size) : ℝ := if i=k then 1 else 0
    refine ⟨e.symm axis,?_⟩
    change squareForm _ _<0;rw [price,e.apply_symm_apply]
    have entry i : d i*(axis i)^2=if i=k then d k else 0 := by by_cases h : i=k <;> simp [axis,h]
    change (∑ i,d i*(axis i)^2)<0
    simpa only [entry,sum_ite_eq',mem_univ,ite_true] using neg
  · intro x kill x0
    change e x k=0 at kill
    have nonzero : e x≠0 := by intro h;exact x0 (e.injective (h.trans e.map_zero.symm))
    obtain ⟨a,ha⟩ : ∃ a,e x a≠0 := by by_contra! h;exact nonzero (funext h)
    have diff : a≠k := fun eq=>ha (eq ▸ kill)
    change 0<squareForm _ _;rw [price]
    apply sum_pos'
    · intro i _;by_cases eq : i=k
      · subst i;rw [kill];norm_num
      · exact mul_nonneg (pos i eq).le (sq_nonneg _)
    · exact ⟨a,mem_univ _,mul_pos (pos a diff) (sq_pos_of_ne_zero ha)⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.single_negative
#print axioms SparseHalfSuite.ReplayBounds.one_negative_inertia

