import Rigidity_ColourAtomRoots
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- Every tied part has mass at most 2/9 in one colour, since three
half-sized intersections of typical neighbourhoods form one independent set. -/
theorem tied_colour_mass_cap (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3) (t : ℝ) :
    μ.real (colourSlice μ W c 0 {t})≤2/9 := by
  let T i := colourSlice μ W c i {t}
  let a := μ.real (T 0)
  by_cases ap : 0<a
  · have tm i := measurable_colourSlice μ wm c (fun j=>(col j).1) i (measurableSet_singleton t)
    have mt i : μ.real (T i)=2*(a/2) := by
      change μ.real (T i)=2*(μ.real (T 0)/2)
      rw [show μ.real (T i)=μ.real (T 0) from equal_colour_slices μ wm wb sy tr c col alpha reg i 0 _ (measurableSet_singleton t)];ring
    have row := (tied_colour_half_mass μ wm wb sy tr c col alpha reg t ap).2
    have deg (i j : Fin 3) (ne : i≠j) : ∀ᵐ x ∂μ,x∈T i → degree (μ.restrict (T j)) W x=a/2 := by
      have alt : ∀ i j : Fin 3,i≠j → j=i+1 ∨ j=i+2 := by decide
      rcases alt i j ne with rfl|rfl
      · exact (row i).mono fun _ v hx=>(v hx).1
      · exact (row i).mono fun _ v hx=>(v hx).2
    have binary := (independence_degree_saturation μ wm wb tr (reg.mono fun _ eq=>eq.trans alpha.symm)).2
    have bin : ∀ᵐ x ∂μ,∀ᵐ y ∂μ,W (x,y)=0 ∨ W (x,y)=1 := by
      apply Measure.ae_ae_of_ae_prod (p:=fun p=>W p=0 ∨ W p=1)
      filter_upwards [binary] with p val
      by_cases pos : p∈edges W
      · exact Or.inr (val.trans (indicator_of_mem pos _))
      · exact Or.inl (val.trans (indicator_of_notMem pos _))
    obtain ⟨x,y,z,⟨rx,ry,rz⟩,s2,s1,s0⟩ := atom_nonedge_roots μ wm wb sy tr T tm (half_pos ap) mt deg bin
    let r : Fin 3→X := ![x,y,z]
    let S (i : Fin 3) := T i ∩ (neighbours W (r (i+1)) ∩ neighbours W (r (i+2)))
    have mr u : MeasurableSet (neighbours W u) := measurable_prodMk_left (measurable_edges wm)
    have stable (i : Fin 3) : stableSet μ W (neighbours W (r i)) := by
      fin_cases i
      · exact rx
      · exact ry
      · exact rz
    have adj (i j : Fin 3) (ne : i≠j) : S i⊆neighbours W (r j) := by
      have alt : ∀ i j : Fin 3,i≠j → j=i+1 ∨ j=i+2 := by decide
      rcases alt i j ne with rfl|rfl
      · exact fun _ v=>v.2.1
      · exact fun _ v=>v.2.2
    have bound := three_root_independent μ c col S (fun i=>(tm i).inter ((mr _).inter (mr _)))
      (fun _ _ h=>h.1.1) r stable adj
    have z0 : μ.real (S 0)=a/2 := s0
    have z1 : μ.real (S 1)=a/2 := by
      change μ.real (T 1 ∩ (neighbours W z ∩ neighbours W x))=a/2
      rw [inter_comm (neighbours W z)];exact s1
    have z2 : μ.real (S 2)=a/2 := s2
    rw [z0,z1,z2,alpha] at bound
    change a≤2/9;linarith
  · change a≤2/9;linarith only [le_of_not_gt ap]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.tied_colour_mass_cap
