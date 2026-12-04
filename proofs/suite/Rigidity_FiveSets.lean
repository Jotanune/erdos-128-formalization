import Main_RealCompletion
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
open Cuts Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def eraseShore (E : I→I→Prop) (s : Finset I) (i j : I) := E i j ∧ ¬(i∈s ∧ j∈s)

instance eraseDecidable (E : I→I→Prop) [DecidableRel E] (s : Finset I) :
    DecidableRel (eraseShore E s) := fun i j=>inferInstanceAs (Decidable (E i j ∧ ¬(i∈s ∧ j∈s)))

theorem restoration (E : I→I→Prop) [DecidableRel E] (s : Finset I) (f : V I) :
    energy (matrixOf E) f=energy (matrixOf (eraseShore E s)) f+energy (matrixOf E) (shore f s) := by
  have point i j : f i*(matrixOf E i j*f j)=f i*(matrixOf (eraseShore E s) i j*f j)
      +shore f s i*(matrixOf E i j*shore f s j) := by
    by_cases h : E i j <;> by_cases u : i∈s <;> by_cases v : j∈s <;> simp [h,u,v,matrixOf,eraseShore,shore]
  unfold energy R4Rounding.cost form row
  simp only [mul_sum]
  rw [←add_div,←sum_add_distrib]
  congr 1
  apply sum_congr rfl;intro i _
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun j _=>point i j)

theorem medium_shore (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (input : DiscreteCompletion) {w : V I} (hw : capacities w) (s : Finset I)
    (lo : 3/8<value w s) (hi : value w s≤1/2) :
    beta (matrixOf E) w≤energy (matrixOf E) (shore w s)+value w s*(1/2-value w s)/2 := by
  let F := eraseShore E s
  have sym : Symmetric F := fun _ _ e=>⟨sy e.1,fun p=>e.2 p.symm⟩
  have irr : Irreflexive F := fun i e=>ir i e.1
  have tri : TriangleFree F := fun i j k a b c=>tf i j k a.1 b.1 c.1
  have ind : Independent F s := fun _ hi _ hj e=>e.2 ⟨hi,hj⟩
  have b := completion_interior input F sym irr tri hw s ind lo hi
  obtain ⟨f,hf,val,_⟩ := optimum (matrixOf F) hw
  have mono := energy_mono (A:=matrixOf E) (fun i j=>by unfold matrixOf;split <;> norm_num)
    (f:=shore f s) (g:=shore w s)
    (fun i=>by by_cases h : i∈s <;> simp [shore,h,(hf.1 i).1])
    (fun i=>by by_cases h : i∈s <;> simp [shore,h,(hf.1 i).2])
  have restored := restoration E s f
  change energy (matrixOf E) f=energy (matrixOf F) f+_ at restored
  linarith only [beta_le (A:=matrixOf E) hw hf,restored,val,mono,b]

theorem large_shore (E : I→I→Prop) [DecidableRel E] {w : V I} (hw : capacities w)
    (s : Finset I) (hi : 1/2≤value w s) : beta (matrixOf E) w≤energy (matrixOf E) (shore w s) := by
  let k := (1/2)/value w s
  have pos : 0<value w s := by linarith
  have k0 : 0≤k := div_nonneg (by norm_num) pos.le
  have k1 : k≤1 := (div_le_one pos).mpr hi
  let f i := k*shore w s i
  have box i : 0≤shore w s i ∧ shore w s i≤w i := by
    by_cases h : i∈s <;> simp [shore,h,hw.1 i]
  have sub i : f i≤shore w s i := mul_le_of_le_one_left (box i).1 k1
  have hf : f∈halves w := by
    refine ⟨fun i=>⟨mul_nonneg k0 (box i).1,(sub i).trans (box i).2⟩,?_⟩
    simp only [f,←mul_sum,shore,sum_ite_mem,univ_inter]
    exact div_mul_cancel₀ _ pos.ne'
  exact (beta_le hw hf).trans (energy_mono (fun i j=>by unfold matrixOf;split <;> norm_num)
    (fun i=>(hf.1 i).1) sub)

theorem five_shores (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (input : DiscreteCompletion) {w : V I} (hw : capacities w)
    (S : Fin 5→Finset I) (twice : ∀ i,(univ.filter (fun k=>i∈S k)).card=2)
    (small : (∑ k,energy (matrixOf E) (shore w (S k)))≤3/160) :
    beta (matrixOf E) w≤1/50+(∑ k,energy (matrixOf E) (shore w (S k)))/5 := by
  let x k := value w (S k)
  let e k := energy (matrixOf E) (shore w (S k))
  let D := ∑ k,e k
  let T := 1/50+D/5
  let l (s : ℝ) := 2/25-3*s/20
  change D≤3/160 at small
  change beta (matrixOf E) w≤T
  have double : ∑ k,x k=2 := by
    have cols i : (∑ k : Fin 5,if i∈S k then w i else 0)=2*w i := by
      rw [←sum_filter];simp [twice]
    have expand k : x k=∑ i,if i∈S k then w i else 0 := by simp [x,value,sum_ite_mem]
    simp_rw [expand]
    rw [sum_comm];simp_rw [cols];rw [←mul_sum,hw.2,mul_one]
  have e0 k : 0≤e k := by
    apply div_nonneg _ (by norm_num)
    apply sum_nonneg;intro i _
    have h j : 0≤shore w (S k) j := by by_cases c : j∈S k <;> simp [shore,c,hw.1 j]
    apply mul_nonneg (h i)
    apply sum_nonneg;intro j _
    apply mul_nonneg _ (h j)
    unfold matrixOf;split <;> norm_num
  have d0 : 0≤D := sum_nonneg (fun k _=>e0 k)
  by_contra! bad
  have thin k : x k<1/2 := by
    by_contra! big
    have b := large_shore E hw (S k) big
    have mx : e k≤D := single_le_sum (fun j _=>e0 j) (mem_univ k)
    change beta (matrixOf E) w≤e k at b
    dsimp [T] at bad;linarith
  have touch k (h : 3/8<x k) : T-l (x k)<e k := by
    have paid := medium_shore E sy ir tf input hw (S k) h (thin k).le
    change beta (matrixOf E) w≤e k+x k*(1/2-x k)/2 at paid
    dsimp [l];nlinarith only [bad,paid,sq_nonneg (x k-2/5)]
  have allbound k : T-l (x k)≤e k := by
    by_cases h : 3/8<x k
    · exact (touch k h).le
    · dsimp [T,l];linarith [e0 k]
  have ex : ∃ k,3/8<x k := by
    by_contra! no
    have h := sum_le_sum (s:=univ) (fun k _=>no k)
    simp only [double,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    norm_num at h
  obtain ⟨k,hk⟩ := ex
  have strict := sum_lt_sum (s:=univ) (fun j _=>allbound j) ⟨k,mem_univ _,touch k hk⟩
  have line j : T-l (x j)=(T-2/25)+(3/20)*x j := by unfold l;ring
  simp only [line,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,double] at strict
  change 5*(T-2/25)+3/20*2<D at strict
  dsimp [T] at strict;linarith
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.restoration
#print axioms SparseHalfSuite.Deletion.medium_shore
#print axioms SparseHalfSuite.Deletion.large_shore
#print axioms SparseHalfSuite.Deletion.five_shores
