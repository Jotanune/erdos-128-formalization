import Inertia_PetersenBipartiteBill
import Main_DensityDirections
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts PentagonGluing
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

theorem minimum_draw {K : Type} [Fintype K] (π f : V K) (law : capacities π) :
    ∃ k,f k≤average π f := by
  obtain ⟨k,_,low⟩ := supported_average π (fun e=>-f e) law.1 (by rw [law.2];norm_num)
    (-average π f) (by rw [law.2,one_mul];simp only [mul_neg,sum_neg_distrib];rfl)
  exact ⟨k,neg_le_neg_iff.mp low⟩

/-- Draw the root hand, respond independently on every opposite panel, then
draw a second uniform hand for the remaining pieces on the root side. -/
theorem rooted_bipartite_cross (C : I→J→M (Fin 10)) (p : V I) (q : V J)
    (pn : ∀ i,0≤p i) (qn : ∀ j,0≤q j) (r : I) (response : ∀ j,OptimalResponses (C r j))
    (columns : ∀ i j,∃ d : ℝ,d≤3 ∧ ∀ t,(∑ s,C i j s t)=d) :
    ∃ (u : I→Fin 60) (v : J→Fin 60),
    (∑ i,∑ j,p i*q j*interfaceCost (C i j) (hand (u i)) (hand (v j))) ≤
       ((15/2)*(∑ i,p i)-(33/10)*p r)*(∑ j,q j) := by
  classical
  choose pick bound using fun j=>receipt_response (response j)
  let π := productLaw uniformHand uniformHand
  have law : capacities π := product_probability uniform_hand_law uniform_hand_law
  let u (e : Fin 60×Fin 60) i := if i=r then e.1 else e.2
  let v (e : Fin 60×Fin 60) j := pick j e.1
  let bill i j (e : Fin 60×Fin 60) := interfaceCost (C i j) (hand (u e i)) (hand (v e j))
  let K i : ℝ := if i=r then 21/5 else 15/2
  have each i j : average π (bill i j)≤K i := by
    rw [product_average]
    by_cases atRoot : i=r
    · subst i
      simpa only [bill,u,v,if_true,K,avg_constant uniformHand uniform_hand_law] using bound j
    · obtain ⟨d,limit,cols⟩ := columns i j
      have row (h : Fin 60) : average uniformHand (fun l=>bill i j (h,l))≤15/2 := by
        change average uniformHand (fun l=>interfaceCost (C i j) (hand (if i=r then h else l)) (hand (pick j h)))≤_
        simp only [if_neg atRoot]
        rw [uniform_interface (C i j) _ (hand_five _) cols];linarith only [limit]
      simpa only [K,if_neg atRoot] using (average_cap uniformHand uniform_hand_law _ (15/2) (fun h _=>row h))
  let price (e : Fin 60×Fin 60) := ∑ i,∑ j,p i*q j*bill i j e
  have count : average π price≤∑ i,∑ j,p i*q j*K i := by
    change average π (fun e=>∑ i,∑ j,p i*q j*bill i j e)≤_
    simp_rw [avg_sum,avg_scale]
    apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
    exact mul_le_mul_of_nonneg_left (each i j) (mul_nonneg (pn i) (qn j))
  have one i : p i*K i=(15/2)*p i-(if i=r then (33/10)*p r else 0) := by
    by_cases eq : i=r
    · subst i;simp only [K,if_true];ring
    · simp only [K,if_neg eq,sub_zero];ring
  have collapse : (∑ i,∑ j,p i*q j*K i)=((15/2)*(∑ i,p i)-(33/10)*p r)*(∑ j,q j) := by
    have swap i j : p i*q j*K i=(p i*K i)*q j := by ring
    simp only [swap,←mul_sum,←sum_mul,one,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]
  rw [collapse] at count
  obtain ⟨e,h⟩ := minimum_draw π price law
  exact ⟨u e,v e,h.trans count⟩
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.minimum_draw
#print axioms SparseHalfSuite.PetersenPieces.rooted_bipartite_cross
