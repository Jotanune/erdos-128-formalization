import Inertia_ForestChoice
import Rigidity_IdealShore
open Finset R3Spectral
namespace SparseHalfSuite.PentagonForest
open PivotCensus Deletion
noncomputable section

def take (p : ℝ) (σ : ℤ) (k i : Fin 5) : ℝ := p*(1+(σ:ℝ)*(dir k i:ℝ))/10
def crossing (m : Fin 5→Fin 32) (a b : Fin 5→ℝ) : ℝ := ∑ s,∑ t,a s*(entry m s t:ℝ)*b t

theorem piece_half (p : ℝ) (p0 : 0≤p) (σ : ℤ) (sign : σ=1 ∨ σ= -1) (k : Fin 5) :
    (∀ i,0≤take p σ k i ∧ take p σ k i≤p/5) ∧ (∑ i,take p σ k i)=p/2 ∧
    energy modelKernel (take p σ k)=p^2/50 := by
  have box i := direction_rules.1 k i
  have mass : (∑ j,(dir k j:ℝ))=0 := by exact_mod_cast direction_rules.2.1 k
  have cost : (∑ j,(1+(σ:ℝ)*(dir k j:ℝ))*(1+(σ:ℝ)*(dir k (j+1):ℝ)))=2 := by
    rcases sign with rfl|rfl
    · simpa only [Int.cast_one,one_mul] using (show (∑ j,(1+(dir k j:ℝ))*(1+(dir k (j+1):ℝ)))=2 by exact_mod_cast (direction_rules.2.2 k).1)
    · simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg] using (show (∑ j,(1-(dir k j:ℝ))*(1-(dir k (j+1):ℝ)))=2 by exact_mod_cast (direction_rules.2.2 k).2)
  refine ⟨fun i=>?_,?_,?_⟩
  · rcases sign with rfl|rfl <;> rcases box i with z|z|z <;> simp [take,z] <;> first | constructor <;> linarith | linarith
  · simp only [take,div_eq_mul_inv,←sum_mul,←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mass]
    ring
  · rw [ideal_energy]
    have term j : take p σ k j*take p σ k (j+1)=(p^2/100)*((1+(σ:ℝ)*(dir k j:ℝ))*(1+(σ:ℝ)*(dir k (j+1):ℝ))) := by unfold take;ring
    simp only [term,←mul_sum,cost];ring

theorem mean_cross (m : Fin 5→Fin 32) (p q : ℝ) (a b : Pivot) :
    crossing m (take p a.2 a.1) (take q b.2 b.1)+crossing m (take p (-a.2) a.1) (take q (-b.2) b.1)=
      (p*q/50)*(((∑ s,∑ t,entry m s t)+a.2*b.2*(∑ s,∑ t,dir a.1 s*(entry m s t*dir b.1 t)):ℤ):ℝ) := by
  have eq s t : take p a.2 a.1 s*(entry m s t:ℝ)*take q b.2 b.1 t+
      take p (-a.2) a.1 s*(entry m s t:ℝ)*take q (-b.2) b.1 t=
      p*q/50*((entry m s t:ℝ)+(a.2:ℝ)*(b.2:ℝ)*((dir a.1 s:ℝ)*((entry m s t:ℝ)*(dir b.1 t:ℝ)))) := by
    simp only [take,Int.cast_neg];ring
  unfold crossing
  push_cast
  simp only [mul_add,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun s _=>sum_congr rfl fun t _=>by linarith only [eq s t]

theorem per_edge (m : Fin 5→Fin 32) (p q : ℝ) (p0 : 0≤p) (q0 : 0≤q) (a b : Pivot)
    (bound : (∑ s,∑ t,entry m s t)+a.2*b.2*(∑ s,∑ t,dir a.1 s*(entry m s t*dir b.1 t))≤(bill (encode m) a.1.val:ℤ)) :
    crossing m (take p a.2 a.1) (take q b.2 b.1)+crossing m (take p (-a.2) a.1) (take q (-b.2) b.1)≤
      p*q*(bill (encode m) a.1.val:ℝ)/50 := by
  rw [mean_cross]
  have pay := mul_le_mul_of_nonneg_left (show (((∑ s,∑ t,entry m s t)+a.2*b.2*(∑ s,∑ t,dir a.1 s*(entry m s t*dir b.1 t)):ℤ):ℝ)≤(bill (encode m) a.1.val:ℝ) by exact_mod_cast bound) (show 0≤p*q/50 by positivity)
  exact pay.trans_eq (by ring)
end
end SparseHalfSuite.PentagonForest
#print axioms SparseHalfSuite.PentagonForest.piece_half
#print axioms SparseHalfSuite.PentagonForest.mean_cross
#print axioms SparseHalfSuite.PentagonForest.per_edge
