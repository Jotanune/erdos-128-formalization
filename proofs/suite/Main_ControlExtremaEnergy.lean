import Main_ControlExtremaSearch
open Finset R3Spectral
namespace SparseHalfSuite.ControlExtrema
variable {I : Type} [Fintype I] [DecidableEq I]

def Orders (l : List I) : Prop := l.Nodup ∧ l.toFinset=univ
instance (l : List I) : Decidable (Orders l) := by unfold Orders;infer_instance

theorem total_all {l : List I} (sites : Orders l) (f : I→ℝ) : total f l=∑ i,f i := by
  rw [total,←List.sum_toFinset f sites.1,sites.2]

theorem pairs_energy (a : I→I→ℕ) (sy : ∀ i j,a i j=a j i) (di : ∀ i,a i i=0)
    (f : I→ℝ) {l : List I} (sites : Orders l) :
    pairs a f l=energy (fun i j=>(a i j:ℝ)) f := by
  have t:=symmetric_sum a sy di f l
  simp only [linear,total_all sites] at t
  unfold energy R4Rounding.cost form row
  have same : (∑ i,f i*(∑ j,(a i j:ℝ)*f j))=∑ i,(∑ j,(a i j:ℝ)*f j)*f i :=
    sum_congr rfl fun _ _=>mul_comm _ _
  rw [same]
  linarith only [t]

omit [Fintype I] [DecidableEq I] in
theorem linear_rescale (p f : I→ℝ) (k : ℝ) (l : List I) :
    linear p (fun i=>k*f i) l=k*linear p f l := by
  induction l with | nil=>simp | cons j l ih=>simp only [linear_cons,ih];ring

omit [Fintype I] [DecidableEq I] in
theorem pairs_rescale (a : I→I→ℕ) (f : I→ℝ) (k : ℝ) (l : List I) :
    pairs a (fun i=>k*f i) l=k^2*pairs a f l := by
  induction l with | nil=>simp [pairs] | cons j l ih=>simp only [pairs,ih,linear_rescale];ring

noncomputable section

def weights (u : I→ℕ) (n : ℕ) : V I := fun i=>(u i:ℝ)/n
omit [DecidableEq I] in
theorem normalized {u : I→ℕ} {n : ℕ} (size : (∑ i,u i)=n) (pos : 0<n) :
    capacities (weights u n) := by
  refine ⟨fun i=>by dsimp [weights];positivity,?_⟩
  have eq : (∑ i,(u i:ℝ))=n := by exact_mod_cast size
  have nz : (n:ℝ)≠0:=by exact_mod_cast pos.ne'
  simp [weights,div_eq_mul_inv,←sum_mul,eq,nz]

omit [DecidableEq I] in
theorem outside_one [Nonempty I] {w f : V I} (hf : f∈halves w) (one : (partialSites w f).card≤1) :
    ∃ j, ∀ i,i≠j→f i=0 ∨ f i=w i := by
  classical
  by_cases live:(partialSites w f).Nonempty
  · obtain ⟨j,hj⟩:=live
    refine ⟨j,fun i neq=>?_⟩
    by_contra! h
    have mem : i∈partialSites w f:=mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hf.1 i).1 (Ne.symm h.1),lt_of_le_of_ne (hf.1 i).2 h.2⟩
    exact neq ((card_le_one.mp one) i mem j hj)
  · refine ⟨Classical.arbitrary I,fun i _=>?_⟩
    by_contra! h
    exact live ⟨i,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hf.1 i).1 (Ne.symm h.1),lt_of_le_of_ne (hf.1 i).2 h.2⟩⟩

theorem lower [Nonempty I] {a : I→I→ℕ} (sy : ∀ i j,a i j=a j i) (di : ∀ i,a i i=0)
    {u : I→ℕ} {n need : ℕ} (size : (∑ i,u i)=n) (pos : 0<n)
    (ordering : I→List I)
    (tests : ∀ j, Orders (ordering j++[j]) ∧ (∀ i∈ordering j,i≠j) ∧
        search a (fun i=>2*u i) j need (fun _=>0) 0 n (ordering j)=true) :
    (need:ℝ)/(4*(n:ℝ)^2)≤beta (fun i j=>(a i j:ℝ)) (weights u n) := by
  let A : M I:=fun i j=>(a i j:ℝ)
  let w:=weights u n
  have hs : symm A:=fun i j=>by dsimp [A];rw [sy i j]
  have hd : ∀ i,A i i=0:=fun i=>by simp [A,di]
  have nn : ∀ i j,0≤A i j:=fun i j=>by dsimp [A];positivity
  obtain ⟨f,hf,ef,one⟩:=extreme_optimum hs hd nn (normalized size pos)
  obtain ⟨j,hj⟩:=outside_one hf one
  obtain ⟨sites,exclude,checked⟩:=tests j
  let k : ℝ:=2*n
  let x : V I:=fun i=>k*f i
  have nz : (n:ℝ)≠0:=by exact_mod_cast pos.ne'
  have kpos : 0<k := by dsimp [k];positivity
  have cap i : k*w i=(2*u i:ℕ) := by dsimp [k,w,weights];push_cast;field_simp;ring
  have box i : 0≤x i ∧ x i≤(2*u i:ℕ) :=
    ⟨mul_nonneg kpos.le (hf.1 i).1,(mul_le_mul_of_nonneg_left (hf.1 i).2 kpos.le).trans_eq (cap i)⟩
  have ends i (h:i∈ordering j) : x i=0 ∨ x i=(2*u i:ℕ) := by
    rcases hj i (exclude i h) with e|e
    · exact Or.inl (by simp [x,e])
    · exact Or.inr (by simpa only [x,e] using cap i)
  have quota : total x (ordering j++[j])=n := by
    rw [total_all sites]
    simp only [x,←mul_sum,hf.2,k];ring
  have cheap:=search_sound box (ordering j) (fun _=>0) 0 n ends quota checked
  have zeroPrice (l : List I) : linear (fun _ : I=>(0:ℝ)) x l=0 := by
    induction l with | nil=>rfl | cons i l ih=>simp [ih]
  simp only [Nat.cast_zero,zeroPrice,zero_add] at cheap
  change (need:ℝ)≤pairs a (fun i=>k*f i) (ordering j++[j]) at cheap
  rw [pairs_rescale,pairs_energy a sy di f sites] at cheap
  apply (div_le_iff₀ (by positivity)).mpr
  change (need:ℝ)≤beta A w*(4*(n:ℝ)^2)
  rw [←ef]
  dsimp only [k] at cheap
  convert cheap using 1
  ring

end
end SparseHalfSuite.ControlExtrema
#print axioms SparseHalfSuite.ControlExtrema.pairs_energy
#print axioms SparseHalfSuite.ControlExtrema.outside_one
#print axioms SparseHalfSuite.ControlExtrema.lower
#print axioms SparseHalfSuite.ControlExtrema.linear_rescale
#print axioms SparseHalfSuite.ControlExtrema.normalized
#print axioms SparseHalfSuite.ControlExtrema.pairs_rescale
#print axioms SparseHalfSuite.ControlExtrema.total_all
