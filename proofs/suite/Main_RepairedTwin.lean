import Main_RepairedModePhysical
open R3Spectral Finset SpectralReplay
namespace SparseHalfSuite.RepairedPhysical
open SparseHalfSuite.ReplayBounds
noncomputable section

def weightQ (i : Fin 18) : ℚ := (graph.units[i.val]!:ℚ)/graph.units.toList.sum
def degreeQ (i : Fin 18) : ℚ := ∑ j : Fin 18, (if graph.adj i.val j.val then weightQ j else 0)

theorem degree_read (i : Fin 18) : (degreeQ i:ℝ)=deg i := by
  unfold degreeQ deg SparseHalfSuite.ReplayBounds.image
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [site_weight]
  change ((if graph.adj i.val j.val then weightQ j else 0 : ℚ):ℝ)=
    (if graph.adj sites[i.val]! sites[j.val]! then 1 else 0)*vertexWeight graph j.val
  rw [site_index i,site_index j]
  have cast : (weightQ j:ℝ)=vertexWeight graph j.val := by simp only [weightQ,vertexWeight,Rat.cast_div,Rat.cast_natCast]
  by_cases edge : graph.adj i.val j.val=true
  · rw [if_pos edge,if_pos edge,one_mul,cast]
  · rw [if_neg edge,if_neg edge,zero_mul,Rat.cast_zero]

theorem twin_coordinates (e : V (Fin 18)) (lam : ℝ) (low : lam<cutoff)
    (eig : ∀ i,row K e i=lam*row B e i) : e 16=e 17 := by
  have twins : ∀ j : Fin 18,graph.adj 16 j.val=graph.adj 17 j.val := by decide +kernel
  have roweq (j : Fin 18) : H 16 j=H 17 j := by
    change (if graph.adj sites[(16:Fin 18).val]! sites[j.val]! then (1:ℝ) else 0)=
      (if graph.adj sites[(17:Fin 18).val]! sites[j.val]! then 1 else 0)
    simp only [site_index];rw [show (16:Fin 18).val=16 from rfl,show (17:Fin 18).val=17 from rfl,twins]
  have sums : row H e 16=row H e 17 := by unfold row;apply sum_congr rfl;intro j _;rw [roweq j]
  have mass : a 16=16/287 ∧ a 17=16/287 := by
    rw [site_weight,site_weight];norm_num [vertexWeight,graph,R4Repaired.data]
  have degrees : deg 16=64/287 ∧ deg 17=64/287 := by
    have d : degreeQ 16=64/287 ∧ degreeQ 17=64/287 := by decide +kernel
    rw [←degree_read,←degree_read,d.1,d.2];norm_num
  have stiff (i : Fin 18) : row K e i=row H e i+(deg i/a i)*e i := by
    simp [row,K,fullStiffness,add_mul,sum_add_distrib,ite_mul]
  have metric (i : Fin 18) : row B e i=(a i)⁻¹*e i := by simp [row,B,fullMass,ite_mul]
  have f:=eig 16;have g:=eig 17
  rw [stiff,metric,degrees.1,mass.1,sums] at f
  rw [stiff,metric,degrees.2,mass.2] at g
  have cut : cutoff<64/287 := by norm_num [cutoff,R4Repaired.spectrum,scale,unitScale]
  have nz : 64/287-lam≠0 := (sub_pos.mpr (low.trans cut)).ne'
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (64/287-lam)*(e 16-e 17)=0 by linarith only [f,g])).resolve_left nz

end
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.degree_read
#print axioms SparseHalfSuite.RepairedPhysical.twin_coordinates
