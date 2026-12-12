import ThirdBorderSelect
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Border
open Vega
noncomputable section
variable {K : Type} [Fintype K] {A : M K} {zone : K→Fin 3}
variable {u : V K} {P Q : V (Fin 3)}
variable {a b c d x y s m r : ℝ}


structure Choice (t j k : Fin 3) : Prop where
  tj : t≠j
  tk : t≠k
  jk : j≠k

variable {t j k : Fin 3}

theorem three (choice : Choice t j k) : ∀ i:Fin 3,i=t ∨ i=j ∨ i=k := by
  obtain ⟨a,b,c⟩:=choice
  intro i
  omega

theorem three_sum (choice : Choice t j k) (v : V (Fin 3)) :
    ∑ i,v i = v t + v j + v k := by
  have eq : (univ : Finset (Fin 3)) = {t,j,k} := by
    ext i
    simp [three choice i]
  rw [eq,sum_insert (by simp [choice.tj,choice.tk]),sum_insert (by simp [choice.jk]),sum_singleton]
  ring

def pair (j k : Fin 3) (a b : ℝ) : V (Fin 3) :=
  fun i=>if i=j then a else if i=k then b else 0

def whole (zone : K→Fin 3) (u : V K) (t : Fin 3) : V K :=
  fun v=>if zone v=t then u v else 0

theorem pair_sum (choice : Choice t j k) (a b : ℝ) : ∑ i,pair j k a b i = a+b := by
  rw [three_sum choice]
  simp [pair,choice.tj,choice.tk,choice.jk.symm]

theorem whole_cost (pure : ∀ i j,zone i=zone j → A i j=0) :
    energy A (whole zone u t)=0 := by
  unfold energy R4Rounding.cost form row whole
  suffices (∑ i,(if zone i=t then u i else 0)*
      ∑ j,A i j*(if zone j=t then u j else 0))=0 by rw [this,zero_div]
  apply sum_eq_zero
  intro i _
  by_cases it : zone i=t
  · apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro j _
    by_cases jt : zone j=t
    · rw [pure i j (it.trans jt.symm),zero_mul]
    · simp [jt]
  · simp [it]

theorem whole_charge (pure : ∀ i j,zone i=zone j → A i j=0)
    (choice : Choice t j k) :
    energy (matrix A zone) (profile (whole zone u t) (pair j k a b) (pair j k c d) x y)=
       edgeCost a b c d x y := by
  rw [profile_energy,whole_cost pure,zone_integral]
  have no : (∑ i,whole zone u t i *(pair j k a b (zone i)+pair j k c d (zone i)))=0 := by
    apply sum_eq_zero
    intro i _
    by_cases h : zone i=t
    · simp [whole,pair,h,choice.tj,choice.tk]
    · simp [whole,h]
  rw [no,pair_sum choice,pair_sum choice,three_sum choice]
  simp [pair,choice.tj,choice.tk,choice.jk.symm,edgeCost]

theorem realize (pure : ∀ i j,zone i=zone j → A i j=0)
    (law : capacities (profile u P Q x y))
    (choice : Choice t j k)
    (picked : Selection (P j) (P k) (Q j) (Q k) x y (1/2-zonal zone u t)) :
    beta (matrix A zone) (profile u P Q x y)<1/50 := by
  obtain ⟨a,b,c,d,X,Y,pa,pb,pc,pd,px,py,total,bill⟩:=picked
  have core (v : K) : 0≤whole zone u t v ∧ whole zone u t v≤u v := by
    have hu : 0≤u v := law.1 (.inl v)
    by_cases h : zone v=t <;> simp [whole,h,hu]
  have positive (i : Fin 3) : 0≤pair j k a b i ∧ pair j k a b i≤P i := by
    have ok : 0≤P i := law.1 (.inr (.inl i))
    rcases three choice i with rfl|rfl|rfl
    · simp [pair,choice.tj,choice.tk,ok]
    · simpa [pair] using pa
    · simpa [pair,choice.jk.symm] using pb
  have negative (i : Fin 3) : 0≤pair j k c d i ∧ pair j k c d i≤Q i := by
    have ok : 0≤Q i := law.1 (.inr (.inr (.inl i)))
    rcases three choice i with rfl|rfl|rfl
    · simp [pair,choice.tj,choice.tk,ok]
    · simpa [pair] using pc
    · simpa [pair,choice.jk.symm] using pd
  have pay := profile_half core positive negative px py (by
    rw [pair_sum choice,pair_sum choice]
    change zonal zone u t+(a+b)+(c+d)+X+Y=1/2
    linarith only [total])
  exact (beta_le law pay).trans_lt ((whole_charge pure choice).trans_lt bill)

end
end SparseHalfSuite.Graphon.Third.Border
#print axioms SparseHalfSuite.Graphon.Third.Border.three
#print axioms SparseHalfSuite.Graphon.Third.Border.three_sum
#print axioms SparseHalfSuite.Graphon.Third.Border.pair_sum
#print axioms SparseHalfSuite.Graphon.Third.Border.whole_cost
#print axioms SparseHalfSuite.Graphon.Third.Border.whole_charge
#print axioms SparseHalfSuite.Graphon.Third.Border.realize
