import R4_Bipartite
open Finset R3Spectral
namespace R4Bip
noncomputable section
variable {L R I : Type} [Fintype L] [Fintype R] [DecidableEq R]
def gram3 (x y z : I → ℝ) : M I :=fun i j=>x i*x j+y i*y j+z i*z j
theorem gram3corr [Fintype I] (x y z : I → ℝ) (units : ∀ i,(x i)^2+(y i)^2+(z i)^2=1) :
    gram3 x y z∈corr := by
  refine ⟨fun i j=>by simp [gram3,mul_comm],fun i=>by simpa [gram3,pow_two] using units i,?_⟩
  intro u
  have eq : form (gram3 x y z) u u=(∑ i,u i*x i)^2+(∑ i,u i*y i)^2+(∑ i,u i*z i)^2:=by
    simp only [gram3,form,row,pow_two,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;ring
  rw [eq];positivity
theorem gram3center [Fintype I] (w x y z : I → ℝ) (hx : (∑ i,w i*x i)=0)
    (hy : (∑ i,w i*y i)=0) (hz : (∑ i,w i*z i)=0) (i : I) : row (gram3 x y z) w i=0 := by
  calc
    _ = x i*(∑ j,w j*x j)+y i*(∑ j,w j*y j)+z i*(∑ j,w j*z j) := by
      simp only [row,gram3,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro j _;ring
    _ = _ := by rw [hx,hy,hz];ring

/-- Left and right index sets are the two shores. Each cross edge occurs once.
The returned Gram is centered on the whole vertex set. -/
theorem bipartiteGram (u : L → ℝ) (w : R → ℝ) (J : L → Finset R)
    (u0 : ∀ i,0≤u i) (w0 : ∀ i,0≤w i) (atoms : ∀ i,w i≤cap)
    (a b : ℝ) (left : ∑ i,u i=a) (right : ∑ i,w i=b) (a0 : 0<a)
    (sm : a≤b) (ab : a+b=1) (degrees : ∀ i,(∑ j∈J i,w j)≤cap) :
    ∃ G : M (L ⊕ R),G∈corr ∧ (∀ i,row G (Sum.elim u w) i=0) ∧
      (∑ i,u i*∑ j∈J i,w j*(1+G (.inl i) (.inr j)))≤cap^2/2 := by
  classical
  have witness : Nonempty (Axis w a):=by
    by_cases h : ∀ i,2*w i≤b
    · exact light w a b w0 a0.le (a0.trans_le sm) sm ab right h
    · push_neg at h;obtain ⟨i,hi⟩:=h
      exact heavy w a b i w0 a0 sm ab right (atoms i) hi
  obtain ⟨g⟩:=witness
  let x : L ⊕ R → ℝ:=Sum.elim (fun _=>-1) g.x
  let y : L ⊕ R → ℝ:=Sum.elim (fun _=>0) g.y
  let z : L ⊕ R → ℝ:=Sum.elim (fun _=>0) g.z
  have unit (i) : (x i)^2+(y i)^2+(z i)^2=1:=by
    cases i with
    | inl i=>norm_num [x,y,z]
    | inr j=>exact g.unit j
  refine ⟨gram3 x y z,gram3corr x y z unit,?_,?_⟩
  · intro i
    apply gram3center
    · simp [x,Fintype.sum_sum_type,g.X,left]
    · simp [y,Fintype.sum_sum_type,g.Y]
    · simp [z,Fintype.sum_sum_type,g.Z]
  · have eq (i : L) (j : R) : 1+gram3 x y z (.inl i) (.inr j)=1-g.x j := by simp [gram3,x,y,z,sub_eq_add_neg]
    simp_rw [eq]
    apply (mul_le_mul_iff_of_pos_left a0).mp
    rw [Finset.mul_sum]
    calc
      _ = ∑ i,u i*(a*∑ j∈J i,w j*(1-g.x j)) := by
        apply Finset.sum_congr rfl;intro i _;ring
      _ ≤ ∑ i,u i*(cap^2/2) := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (g.price _ (degrees i)) (u0 i))
      _ = _ := by rw [←Finset.sum_mul,left]
theorem atomBound {w D : I → ℝ} (hb : ∀ i,∃ j,w i≤D j) (capD : ∀ i,D i≤cap) : ∀ i,w i≤cap := by
  intro i; obtain ⟨j,h⟩:=hb i; exact h.trans (capD j)

theorem reassemble (cross inside mono q : ℝ) (small : cross≤cap^2/2)
    (pair : inside≤2*mono) (primal : q≤cross+inside) :
    q≤844561/12500000+2*mono := by
  have h : cap^2/2=(844561/12500000:ℝ):=by norm_num
  linarith only [small,pair,primal,h]
#print axioms bipartiteGram
#print axioms reassemble
end
end R4Bip
