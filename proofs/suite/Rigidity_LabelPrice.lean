import Rigidity_WeightedMantel
open Finset
namespace SparseHalfSuite.Deletion
noncomputable section

def labelPrice (a : Fin 5→ℝ) (i : Fin 5) := a (i+4)+a (i+1)
def holes (a : Fin 5→ℝ) := ∑ i,a i*a (i+1)

theorem pentagon_prices (a : Fin 5→ℝ) :
    (∑ i,labelPrice a i)=2*∑ i,a i ∧ (∑ i,a i*labelPrice a i)=2*holes a := by
  constructor
  · simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    change (a 4+a 1)+((a 0+a 2)+((a 1+a 3)+((a 2+a 4)+(a 3+a 0))))=2*(a 0+(a 1+(a 2+(a 3+a 4))))
    ring
  · simp only [holes,Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    change a 0*(a 4+a 1)+(a 1*(a 0+a 2)+(a 2*(a 1+a 3)+(a 3*(a 2+a 4)+a 4*(a 3+a 0))))=
      2*(a 0*a 1+(a 1*a 2+(a 2*a 3+(a 3*a 4+a 4*a 0))))
    ring

theorem opposite_prices (a : Fin 5→ℝ) (i : Fin 5) :
    labelPrice a (i+2)+labelPrice a (i+3)=(∑ j,a j)-a i := by
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with h|h|h|h|h <;> subst i
  · change (a 1+a 3)+(a 2+a 4)=(a 0+(a 1+(a 2+(a 3+a 4))))-a 0;ring
  · change (a 2+a 4)+(a 3+a 0)=(a 0+(a 1+(a 2+(a 3+a 4))))-a 1;ring
  · change (a 3+a 0)+(a 4+a 1)=(a 0+(a 1+(a 2+(a 3+a 4))))-a 2;ring
  · change (a 4+a 1)+(a 0+a 2)=(a 0+(a 1+(a 2+(a 3+a 4))))-a 3;ring
  · change (a 0+a 2)+(a 1+a 3)=(a 0+(a 1+(a 2+(a 3+a 4))))-a 4;ring

theorem two_cheapest (a : Fin 5→ℝ) (a0 : ∀ i,0≤a i) :
    ∃ k l : Fin 5,k≠l ∧ labelPrice a k≤labelPrice a l ∧
      (∀ j,j≠k → labelPrice a l≤labelPrice a j) ∧
      5*(labelPrice a k+labelPrice a l)^2≤16*holes a := by
  let b := labelPrice a
  obtain ⟨k,_,least⟩ := exists_min_image (univ : Finset (Fin 5)) b univ_nonempty
  have n2 : k+2≠k := by omega
  have n3 : k+3≠k := by omega
  have e : (univ.erase k).Nonempty := ⟨k+2,mem_erase.mpr ⟨n2,mem_univ _⟩⟩
  obtain ⟨l,hl,next⟩ := exists_min_image (univ.erase k) b e
  have hkl := (mem_erase.mp hl).1.symm
  have low := least l (mem_univ _)
  have rest j (hj : j≠k) := next j (mem_erase.mpr ⟨hj,mem_univ _⟩)
  refine ⟨k,l,hkl,low,rest,?_⟩
  let p := b k
  let q := b l
  let A := ∑ i,a i
  have p0 : 0≤p := add_nonneg (a0 _) (a0 _)
  have q0 : 0≤q := add_nonneg (a0 _) (a0 _)
  have pq : p≤q := low
  have aMass : (∑ i∈univ.erase k,a i)=A-a k := by
    have := add_sum_erase (univ : Finset (Fin 5)) a (mem_univ k);dsimp [A];linarith
  have count : (univ.erase k).card=4 := by simp
  have other := sum_le_sum (s:=univ.erase k) (fun i hi=>rest i (mem_erase.mp hi).1)
  simp only [sum_const,count,nsmul_eq_mul] at other
  have total := add_sum_erase (univ : Finset (Fin 5)) b (mem_univ k)
  obtain ⟨s1,s2⟩ := pentagon_prices a
  change (∑ i,b i)=2*A at s1
  change (∑ i,a i*b i)=2*holes a at s2
  norm_num at other
  change p+_=_ at total
  change 4*q≤_ at other
  have budget : p+4*q≤2*A := by linarith only [s1,total,other]
  have priced := sum_le_sum (s:=univ.erase k) (fun i hi=>
    mul_le_mul_of_nonneg_left (rest i (mem_erase.mp hi).1) (a0 i))
  rw [←sum_mul,aMass] at priced
  have sep := add_sum_erase (univ : Finset (Fin 5)) (fun i=>a i*b i) (mem_univ k)
  have pay : p*a k+q*(A-a k)≤2*holes a := by
    change (A-a k)*q≤_ at priced
    change a k*p+_=_ at sep
    nlinarith only [priced,sep,s2]
  have add0 := add_nonneg p0 q0
  change 5*(p+q)^2≤16*holes a
  by_cases sm : 2*a k≤A
  · have step := mul_nonneg (sub_nonneg.mpr pq) (sub_nonneg.mpr sm)
    have den : 5*(p+q)≤4*A := by linarith
    nlinarith only [pay,step,mul_le_mul_of_nonneg_left den add0]
  · have step := mul_nonneg p0 (show 0≤2*a k-A by linarith)
    have opp := opposite_prices a k
    have amount : p+q≤A-a k := by linarith only [pq,rest (k+2) n2,rest (k+3) n3,opp]
    nlinarith only [step,pay,mul_le_mul_of_nonneg_left amount add0,sq_nonneg (p+q)]
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.pentagon_prices
#print axioms SparseHalfSuite.Deletion.opposite_prices
#print axioms SparseHalfSuite.Deletion.two_cheapest
