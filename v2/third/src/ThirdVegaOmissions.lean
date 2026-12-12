import ThirdVegaSetup
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Crown
open Vega Border Minimum PathStructure Regular DegreeReduction Cuts
noncomputable section
variable {n : ℕ}


namespace Weighted
variable {w : V (Site n)} (h : Weighted w)
include h

theorem omissions (i : Core n) (active : 0<core w i) (J : Core n→Prop)
    [DecidablePred J] (other : ∀ l,J l → zone l≠zone i)
    (miss : ∀ l,J l → base n i l=0) :
    (∑ l,if J l then core w l else 0)+price w (zone i) ≤ border w (zone i) := by
  have cap (l : Core n) :
      (if J l then core w l else 0)+(if zone l=zone i then core w l else 0)+
        base n i l*core w l ≤ core w l := by
    by_cases inJ : J l
    · simp [inJ,other l inJ,miss l inJ]
    by_cases same : zone l=zone i
    · simp [inJ,same,pure i l same.symm]
    simpa [inJ,same] using mul_le_of_le_one_left (h.setup.unc l) (entries n i l).2
  have sum:=sum_le_sum (s:=univ) (fun l _=>cap l)
  simp only [sum_add_distrib] at sum
  change (∑ l,if J l then core w l else 0)+border w (zone i)+
    row (base n) (core w) i≤∑ l,core w l at sum
  unfold price Border.slack excess
  unfold border at sum ⊢
  linarith only [sum,h.setup.core i active,h.setup.total]

theorem miss_pair (i j k : Core n) (active : 0<core w i) (jk : j≠k)
    (ji : zone j≠zone i) (ki : zone k≠zone i)
    (mj : base n i j=0) (mk : base n i k=0) :
    core w j+core w k+price w (zone i) ≤ border w (zone i) := by
  have om:=h.omissions i active (fun l=>l∈({j,k}:Finset (Core n))) (by
    simp only [mem_insert,mem_singleton]
    rintro l (rfl|rfl) <;> assumption) (by
    simp only [mem_insert,mem_singleton]
    rintro l (rfl|rfl) <;> assumption)
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_insert (by simp [jk]),sum_singleton] at om
  exact om

theorem blue_large : border w 2+price w 1 ≤ border w 1 := by
  let i : Fin (n+2) := ⟨n+1,by omega⟩
  apply h.omissions (blue i) (h.blue_pos i) (fun l=>zone l=2)
  · intro l hl
    rw [hl]
    simp [zone,red,blue]
  · intro l hl
    rcases l with l|l|l
    · simp [zone] at hl
    · simp [zone] at hl
    change base n (blue i) (green l)=0
    rw [bg,if_neg (by dsimp [i];omega)]

theorem red_large (rooted : 0<w (root n)) : border w 2+price w 0 ≤ border w 0 := by
  apply h.omissions (red 0) rooted (fun l=>zone l=2)
  · intro l hl
    rw [hl]
    simp [zone,red,blue]
  · intro l hl
    rcases l with l|l|l
    · simp [zone] at hl
    · simp [zone] at hl
    change base n (red 0) (green l)=0
    rw [symmetry n,gr]
    simp

theorem ordered (j k : Fin 3) (mass : border w k+price w j≤border w j) :
    0≤(left w j-left w k)*(right w j-right w k) := by
  obtain ⟨a,b⟩:=h.setup.nonneg j
  obtain ⟨c,d⟩:=h.setup.nonneg k
  unfold border price Border.slack excess at mass
  unfold excess at a b c d
  exact mul_nonneg (by linarith only [mass,a,d]) (by linarith only [mass,b,c])

theorem red_finish (mass : 1/10≤border w 0) (small : price w 1+price w 2<1/15) :
    beta (graph n) w<1/50 :=
  h.finish (show Choice 0 1 2 from ⟨by decide,by decide,by decide⟩)
    (Or.inl ⟨mass,small,h.ordered 1 2 h.blue_large⟩)
end Weighted

end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.omissions
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.miss_pair
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.blue_large
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.red_large
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.ordered
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.red_finish
