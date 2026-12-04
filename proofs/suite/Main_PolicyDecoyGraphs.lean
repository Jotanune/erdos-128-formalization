import Main_PolicyDecoyWalk
import R4_SixDecoys
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

structure SeparatedGraph (d : R2Replay.Data) : Prop where
  size : d.graph.units.size=13
  pair : d.graph.units[11]! = d.graph.units[12]!
  layout : ∀ i j : Fin 13,d.graph.adj i.val j.val=decoyAdj i j
  valid : d.graph.valid=true
  symmetry : ∀ p : Bool,SwapGraph d.graph size p
  spread : CheckSpread d

theorem six_graphs : ∀ d∈[R4Six.g0,R4Six.g1,R4Six.g2,R4Six.g3,R4Six.g4,R4Six.g5],SeparatedGraph d := by
  intro d h
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨rfl,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,Or.inr (by decide +kernel)⟩

theorem six_openings (d : R2Replay.Data) (member : d∈[R4Six.g0,R4Six.g1,R4Six.g2,R4Six.g3,R4Six.g4,R4Six.g5]) (p : Bool) :
    let w : V (Fin 13):=fun i=>vertexWeight d.graph i.val
    (∀ u : V (Fin 13),(∑ i,∑ j,if d.graph.adj i.val j.val then w i*w j*(u i+u j)^2 else 0)=0 ↔
      ∃ c : ℝ,∀ i,u i=c*edgeSign i) ∧ signlessSum w (raySign p)=0 ∧
    (∀ t : ℝ,0≤t → t≤1/2 → (∑ i,edgeMotion w p t i)=1/2 ∧
      ∀ i,0≤edgeMotion w p t i ∧ edgeMotion w p t i≤w i) ∧
    (∀ i,edgeMotion w p (1/2) i=openedValue d.graph p i.val) ∧
    (∀ t : ℝ,1/2<t → ∃ i,w i<edgeMotion w p t i) := by
  have g:=six_graphs d member
  exact isolated_edge_opening d.graph p g.size g.pair g.valid g.layout
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.six_graphs
#print axioms SparseHalfSuite.ReplayBounds.six_openings
