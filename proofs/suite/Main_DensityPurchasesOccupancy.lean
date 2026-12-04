import Main_DensityMatching
open Finset
namespace SparseHalfSuite.DensityWindow
noncomputable section

theorem quota_digits {p : ℝ} (p0 : 0≤p) (p1 : p≤1) :
    ∃ (m : Fin 12) (q : ℝ), 0≤q ∧ q≤1 ∧ (m.val:ℝ)+q=12*p := by
  by_cases top : p=1
  · exact ⟨11,1,by norm_num,le_rfl,by norm_num [top]⟩
  have pos : 0≤12*p:=by positivity
  have lower:=Nat.floor_le pos
  have upper:=Nat.lt_floor_add_one (12*p)
  have strict := lt_of_le_of_ne p1 top
  have size : ⌊12*p⌋₊ < 12 := (Nat.floor_lt pos).mpr (by push_cast;linarith)
  exact ⟨⟨_,size⟩,12*p-⌊12*p⌋₊,sub_nonneg.mpr lower,by linarith,by simp⟩

theorem occupancy {p : ℝ} (p0 : 0≤p) (p1 : p≤1) :
    ∃ z : Fin 12→ℝ,(∀ i,0≤z i ∧ z i≤1) ∧ (∑ i,z i)=12*p ∧
      (∑ i,z i*(1-z i))≤1/4 := by
  classical
  obtain ⟨m,q,q0,q1,eq⟩:=quota_digits p0 p1
  let z (i : Fin 12):ℝ:=(if i<m then 1 else 0)+(if i=m then q else 0)
  have limits i : 0≤z i ∧ z i≤1 := by
    by_cases bit : i=m
    · simpa [z,bit] using And.intro q0 q1
    · by_cases less : i<m <;> simp [z,bit,less]
  have sum : (∑ i,z i)=m.val+q := by
    have eqset : (univ.filter (fun i : Fin 12=>i<m))=Finset.Iio m := by ext i; simp
    simp [z,sum_add_distrib,←Finset.card_filter,eqset,Fin.card_Iio]
  have term i : z i*(1-z i)=if i=m then q*(1-q) else 0 := by
    by_cases hit : i=m
    · simp [z,hit]
    · by_cases less : i<m <;> simp [z,hit,less]
  exact ⟨z,limits,sum.trans eq,by simp_rw [term];simp;nlinarith [sq_nonneg (q-1/2)]⟩

theorem variance_bound {z : Fin 12→ℝ} {p : ℝ} (mass : (∑ i,z i)=12*p)
    (loss : (∑ i,z i*(1-z i))≤1/4) :
    let v := (∑ i,z i^2)/12-p^2
    0≤v ∧ p*(1-p)-1/48≤v := by
  intro v
  have l : (∑ i,z i*(1-z i))=12*p-(∑ i,z i^2) := by
    simp_rw [show ∀ i,z i*(1-z i)=z i-z i^2 from fun i=>by ring,sum_sub_distrib,mass]
  have a : 0≤∑ i,(z i-p)^2 :=sum_nonneg (fun i _=>sq_nonneg _)
  have ex (i : Fin 12) : (z i-p)^2=z i^2-2*p*z i+p^2:=by ring
  simp_rw [ex] at a
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,mass,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at a
  dsimp [v];constructor <;> nlinarith only [a,l,loss]

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.quota_digits
#print axioms SparseHalfSuite.DensityWindow.occupancy
#print axioms SparseHalfSuite.DensityWindow.variance_bound
