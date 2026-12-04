import Inertia_PetersenInterface
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Every pair of leaves is absent in a star. It pays the average excess
unless a unique heavy leaf dominates all other mass, when a fixed pair is used. -/
theorem star_credit (b : V J) (bn : ∀ j,0≤b j) (a : ℝ) (H : Finset J)
    (heavy : ∀ j∈H,a<6*b j) :
    let n := ∑ j,b j
    let m := ∑ j∈H,b j
    a*m/5≤2*(n^2-∑ j,(b j)^2) ∨ ∃ j∈H,3*(n-b j)≤b j := by
  intro n m
  have room j : b j≤n := single_le_sum (fun i _=>bn i) (mem_univ j)
  let e j := b j*(n-b j)
  have nn j : 0≤e j := mul_nonneg (bn j) (sub_nonneg.mpr (room j))
  have edges : (∑ j,e j)=n^2-∑ j,(b j)^2 := by
    change (∑ j,b j*(n-b j))=_
    simp only [mul_sub,sum_sub_distrib,←sum_mul,←sq];change n*n-_=n^2-_;ring
  by_cases spread : ∀ j∈H,a≤10*(n-b j)
  · left
    have cap j (hj : j∈H) : a*b j≤10*e j := by
      have := mul_le_mul_of_nonneg_right (spread j hj) (bn j)
      dsimp [e];nlinarith only [this]
    have sum := sum_le_sum (s:=H) (fun j hj=>cap j hj)
    rw [←mul_sum,←mul_sum] at sum
    have all := sum_le_univ_sum_of_nonneg (s:=H) (fun i=>nn i)
    rw [edges] at all
    change a*(∑ j∈H,b j)/5≤_;linarith only [sum,all]
  · push_neg at spread
    obtain ⟨j,hj,fail⟩ := spread
    let T := univ.erase j
    have total : (∑ k∈T,b k)+b j=n := sum_erase_add _ _ (mem_univ j)
    have small k (ne : k≠j) : b k≤n-b j := by
      have h := single_le_sum (f:=b) (fun i _=>bn i) (mem_erase.mpr ⟨ne,mem_univ k⟩ : k∈T)
      linarith only [h,total]
    have unique : H={j} := by
      ext k;constructor
      · intro hk;by_contra miss
        have ne : k≠j := fun eq=>miss (mem_singleton.mpr eq)
        linarith only [small k ne,heavy k hk,fail,room j]
      · intro hk;exact (mem_singleton.mp hk).symm ▸ hj
    by_cases enough : a≤20*(n-b j)
    · left
      have inc k (hk : k∈T) : b j*b k≤e k := by
        have rem := small k (mem_erase.mp hk).1
        exact mul_comm (b j) (b k) ▸ mul_le_mul_of_nonneg_left (by linarith only [rem] : b j≤n-b k) (bn k)
      have count := sum_le_sum (s:=T) (fun k hk=>inc k hk)
      rw [←mul_sum] at count
      have all := sum_erase_add univ e (mem_univ j)
      change (∑ k∈T,e k)+e j=∑ k,e k at all
      rw [edges] at all
      change a*(∑ k∈H,b k)/5≤_;rw [unique,sum_singleton]
      have key := mul_le_mul_of_nonneg_left enough (bn j)
      change (∑ k∈T,e k)+b j*(n-b j)=_ at all
      have rest : (∑ k∈T,b k)=n-b j := by linarith only [total]
      rw [rest] at count
      nlinarith only [all,count,key]
    · right;refine ⟨j,hj,?_⟩
      linarith only [heavy j hj,not_le.mp enough,room j]
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.star_credit
