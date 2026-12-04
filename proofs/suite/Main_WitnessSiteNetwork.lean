import Main_WitnessSiteTransport
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SparseHalfSuite.OneSite
open BigOperators
def siteDemand (l : Law) (i : Fin l.sites.length) : ℚ :=
  (l.sites.get i).mass*(l.sites.get i).d
def siteCapacity (l : Law) (i j : Fin l.sites.length) : ℚ :=
  let u := l.sites.get i
  let v := l.sites.get j
  if u.W+v.W≤1 then u.mass*v.mass else 0
def sent (l : Law) (i j : Fin l.sites.length) : ℚ :=
  (((l.shipment[i.val]?.getD [])[j.val]?.getD 0 : Int):ℚ)/(l.denominator:ℚ)^2

abbrev Saturates (l : Law) : Prop :=
  (∀ i j, 0≤sent l i j ∧ sent l i j≤siteCapacity l i j) ∧
  (∀ i, ∑ j, sent l i j=siteDemand l i) ∧ (∀ j, ∑ i, sent l i j=siteDemand l j)

theorem hall {l : Law} (f : Saturates l) (S : Finset (Fin l.sites.length)) :
    ∑ i∈S, siteDemand l i ≤ ∑ j, min (siteDemand l j) (∑ i∈S,siteCapacity l i j) := by
  calc
    ∑ i∈S, siteDemand l i = ∑ i∈S, ∑ j,sent l i j := Finset.sum_congr rfl fun i _ => (f.2.1 i).symm
    _ = ∑ j, ∑ i∈S,sent l i j := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      apply le_min
      · rw [←f.2.2 j]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => (f.1 i j).1)
      · exact Finset.sum_le_sum fun i _ => (f.1 i j).2

#print axioms SparseHalfSuite.OneSite.hall
end SparseHalfSuite.OneSite
