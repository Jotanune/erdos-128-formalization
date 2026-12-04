import Main_WitnessSiteLeaf0
import Main_WitnessSiteLeaf1
import Main_WitnessSiteLeaf2

namespace SparseHalfSuite.OneSite
open BigOperators

theorem probabilities {l : Law} (h : lawOK l=true) :
    (l.sites.map Site.mass).sum=1 ∧ (∀ v∈l.sites, 0<v.mass) ∧
    (l.sites.map (fun v => v.mass*v.d)).sum=l.reportedDemand := by
  simp only [lawOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,mass,demand⟩,cells⟩ := h
  refine ⟨mass,?_,demand⟩
  intro v hv
  have p := cells v hv
  simp only [cellValid,decide_eq_true_eq] at p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,pos⟩ := p
  exact pos

def labelledSites (l : Law) : Nat := ((l.sites.map fun v =>
  (v.d,v.W,v.dcell.lo,v.dcell.hi,v.wcell.lo,v.wcell.hi)).eraseDups).length

theorem boundary_pair :
    ((Leaf2.data.sites.filter fun v => decide (v.d=14704/68625 ∧ v.W=1/2)).map
      (fun v => (v.wcell.lo,v.wcell.hi)))=
      [(49/100,1/2),(1/2,51/100)] := by decide +kernel

def Certified (l : Law) (n distinct r : Nat) : Prop :=
  l.sites.length=n ∧ labelledSites l=n ∧ positions l=distinct ∧ l.nrows=r ∧ lawOK l=true ∧
  (l.sites.map Site.mass).sum=1 ∧ (∀ v∈l.sites,0<v.mass) ∧
  (totals l).length=r ∧ (∀ z∈totals l,0≤z) ∧ Saturates l ∧
  (∀ S : Finset (Fin l.sites.length), ∑ i∈S, siteDemand l i ≤ ∑ j, min (siteDemand l j) (∑ i∈S,siteCapacity l i j))

/-- The order of the laws is the order of the three cell-labelled tables printed in the ancillary file. -/
theorem three_frontier_laws : Certified Leaf0.data 7 7 56 ∧ Certified Leaf1.data 6 6 56 ∧ Certified Leaf2.data 9 8 57 := by
  have collect (l : Law) (n d r : Nat) (hs : l.sites.length=n) (labels : labelledSites l=n) (hd : positions l=d) (hr : l.nrows=r)
      (hl : lawOK l=true) (ht : (totals l).length=r) (hp : ∀ v∈totals l,0≤v)
      (sat : Saturates l) : Certified l n d r :=
    ⟨hs,labels,hd,hr,hl,(probabilities hl).1,(probabilities hl).2.1,ht,hp,sat,hall sat⟩
  obtain ⟨s₀,d₀,r₀,l₀,_,_,t₀,p₀,_,f₀,_⟩ := Leaf0.feasible
  obtain ⟨s₁,d₁,r₁,l₁,_,_,t₁,p₁,_,f₁,_⟩ := Leaf1.feasible
  obtain ⟨s₂,d₂,r₂,l₂,_,_,t₂,p₂,_,f₂,_⟩ := Leaf2.feasible
  exact ⟨collect Leaf0.data 7 7 56 s₀ (by decide +kernel) d₀ r₀ l₀ t₀ p₀ f₀,
    collect Leaf1.data 6 6 56 s₁ (by decide +kernel) d₁ r₁ l₁ t₁ p₁ f₁,collect Leaf2.data 9 8 57 s₂ (by decide +kernel) d₂ r₂ l₂ t₂ p₂ f₂⟩

#print axioms SparseHalfSuite.OneSite.boundary_pair
#print axioms SparseHalfSuite.OneSite.probabilities
#print axioms SparseHalfSuite.OneSite.three_frontier_laws
end SparseHalfSuite.OneSite
