import Inertia_ThresholdSlack
import Inertia_IndependentGlue
open Finset R3Spectral
namespace SparseHalfSuite.Balance
open Cuts PentagonGluing
noncomputable section
variable {I Ω : Type} [Fintype I] [Fintype Ω]

theorem balanced_field_identity {A : M I} (w : V I) (hw : capacities w) (π : V Ω) (prob : capacities π)
    (f : Ω→V I) (θ : Ω→ℝ) (hf : ∀ s,f s∈halves w) (legal : ∀ s,LegalThreshold A w (f s) (θ s))
    {b κ : ℝ} (paid : ∀ s,energy A (f s)=b)
    (balanced : ∀ i,average π (fun s=>slackField A (f s) (θ s) i)=κ) :
    κ=average π θ/2-2*b ∧ ∀ i,4*b≤row A (fun j=>average π (fun s=>f s j)) i := by
  let l (s : Ω) (i : I):=slackField A (f s) (θ s) i
  have crossed:=avg_swap w π (fun i s=>l s i)
  have bySite : average w (fun i=>average π (fun s=>l s i))=κ := by
    change average w (fun i=>average π (fun s=>slackField A (f s) (θ s) i))=_
    simp_rw [balanced];apply avg_constant _ hw
  have price1 s : average w (l s)=θ s/2-2*b := by
    change (∑ i,w i*slackField A (f s) (θ s) i)=_
    rw [slack_payment (hf s) (legal s),paid s]
  rw [bySite] at crossed
  change κ=average π (fun s=>average w (l s)) at crossed
  simp_rw [price1] at crossed
  have eq : (fun s=>θ s/2-2*b)=(fun s=>(1/2:ℝ)*θ s)-(fun _=>2*b) := by funext s;simp only [Pi.sub_apply];ring
  rw [eq,map_sub,avg_scale,avg_constant π prob] at crossed
  have bill : κ=average π θ/2-2*b:=by linarith only [crossed]
  refine ⟨bill,?_⟩
  intro i
  have one s : θ s≤row A (f s) i+l s i := by
    have non:=le_max_right 0 (θ s-row A (f s) i);change θ s≤row A (f s) i+max 0 (θ s-row A (f s) i);linarith
  have total:=sum_le_sum (s:=univ) (fun s _=>mul_le_mul_of_nonneg_left (one s) (prob.1 s))
  have kn : 0≤κ := balanced i ▸ sum_nonneg (s:=univ) (fun s _=>mul_nonneg (prob.1 s) (le_max_left 0 (θ s-row A (f s) i)))
  simp only [mul_add,sum_add_distrib] at total
  have swap : (∑ s,π s*row A (f s) i)=row A (fun j=>average π (fun s=>f s j)) i := by
    unfold row; simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro j _
    change (∑ s,π s*(A i j*f s j))=A i j*∑ s,π s*f s j
    rw [mul_sum];apply sum_congr rfl;intro s _;ring
  change average π θ≤(∑ s,π s*row A (f s) i)+average π (fun s=>slackField A (f s) (θ s) i) at total
  rw [swap,balanced] at total
  linarith only [total,kn,bill]
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.balanced_field_identity
