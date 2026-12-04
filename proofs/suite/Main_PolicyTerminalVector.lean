import Main_PolicyFaceState
import Main_PolicyTerminalPrice
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem last_mass {K : Type} [Fintype K] [DecidableEq K] (x u : V K) (i : K) (n s : ℝ)
    (npos : 0<n) (occupied : ∀ j,j≠i → x j=u j/(2*n)) (zero : u i=0)
    (whole : (∑ j,u j)=s) (half : (∑ j,x j)=1/2) :
    x i=(n-s)/(2*n) := by
  have other : (∑ j∈univ.erase i,x j)=(∑ j∈univ.erase i,u j)/(2*n) := by
    rw [div_eq_mul_inv,sum_mul];apply sum_congr rfl;intro j hj;exact occupied j (mem_erase.mp hj).1
  have charged:=sum_erase_add (s:=univ) u (mem_univ i)
  rw [zero,add_zero,whole] at charged
  have bill:=sum_erase_add (s:=univ) x (mem_univ i)
  rw [half,other,charged] at bill
  field_simp [npos.ne'] at bill ⊢
  linarith only [bill]

theorem high_read (g : Graph) (s : State) (i : ℕ) (h : i<g.units.size) :
    ((highUnits g s).toArray[i]!)=(if s.high[i]! then 2*g.units[i]! else 0) := by
  simp [highUnits,h]

theorem high_sum (g : Graph) (s : State) :
    (∑ i : Fin g.units.size,((if s.high[i.val]! then 2*g.units[i.val]! else 0 : ℕ):ℝ))=
      ((highUnits g s).sum:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i=>((if s.high[i]! then 2*g.units[i]! else 0 : ℕ):ℝ))]
  rw [←list_range_sum]
  simp [highUnits,List.map_map,Function.comp_def]

theorem integer_cell (a : Array ℕ) (k i b : ℕ) (hi : i<a.size) :
    ((a.set! k b)[i]!)=if i=k then b else a[i]! := by
  have bound : i<(a.set! k b).size := by simpa [Array.set!] using hi
  rw [getElem!_pos (a.set! k b) i bound,getElem!_pos a i hi]
  by_cases same : i=k
  · subst i;simp [Array.set!,Array.getElem_setIfInBounds,hi]
  · rw [if_neg same]
    have eq : (a.set! k b)[i]?=a[i]? := by simp [Array.set!,Array.getElem?_setIfInBounds,same,Ne.symm same]
    rw [getElem?_pos (a.set! k b) i bound,getElem?_pos a i hi] at eq
    exact Option.some.inj eq

theorem single_site_vector (g : Graph) (s : State) (x : ℕ→ℝ) (truth : FaceState g s x)
    (non : g.units.toList.sum≠0) (single : s.active.size=1) (paid : (highUnits g s).sum≤g.units.toList.sum) :
    ∀ i<g.units.size,x i=terminalVector g s i := by
  let k:=s.active[0]!
  have ksz : 0<s.active.size := by omega
  have active : k∈s.active.toList := by
    dsimp [k];rw [getElem!_pos s.active 0 ksz];exact List.getElem_mem (l:=s.active.toList) (by simpa using ksz)
  have key := truth.indices k active
  have only (i : ℕ) (hi : i∈s.active.toList) : i=k := by
    obtain ⟨j,hj,h⟩:=List.getElem_of_mem hi
    have jsize : j<s.active.size := by simpa using hj
    have zero : j=0 := by omega
    subst j;simpa [k,getElem!_pos s.active 0 ksz] using h.symm
  let n : ℝ:=g.units.toList.sum
  let u (i : ℕ):=((if s.high[i]! then 2*g.units[i]! else 0 : ℕ):ℝ)
  have np : 0<n := by dsimp only [n];exact_mod_cast Nat.pos_of_ne_zero non
  have rest (i : ℕ) (hi : i<g.units.size) (notkey : i≠k) : x i=u i/(2*n) := by
    rw [truth.fixed i hi (fun hit=>notkey (only i hit))]
    cases h : s.high[i]! <;> simp [h,u,n,vertexWeight]
    ring
  have empty : u k=0 := by simp [u,(truth.free k active).2.2]
  have ix:=last_mass (fun i : Fin g.units.size=>x i.val) (fun i=>u i.val) ⟨k,key⟩ n (highUnits g s).sum np
    (fun j ne=>rest j.val j.isLt (fun h=>ne (Fin.ext h))) empty (high_sum g s) truth.quota
  have size : (highUnits g s).toArray.size=g.units.size := by simp [highUnits]
  intro i hi
  unfold terminalVector finalUnits
  rw [integer_cell _ _ _ _ (size.symm ▸ hi)]
  by_cases same : i=k
  · subst i;rw [if_pos rfl,Nat.cast_sub paid]
    simpa [n,div_eq_mul_inv] using ix
  · rw [if_neg same,high_read g s i hi]
    simpa only [u,n,div_eq_mul_inv] using rest i hi same

theorem terminal_vector_matches (g : Graph) (s : State) (x : ℕ→ℝ) (truth : FaceState g s x)
    (num den : ℕ) (non : g.units.toList.sum≠0) (ok : terminal g s num den=true) :
    ∀ i<g.units.size,x i=terminalVector g s i := by
  obtain ⟨single,paid,_,_,_,_⟩:=terminal_receipt g s num den ok
  exact single_site_vector g s x truth non single paid
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.single_site_vector
#print axioms SparseHalfSuite.ReplayBounds.last_mass
#print axioms SparseHalfSuite.ReplayBounds.high_read
#print axioms SparseHalfSuite.ReplayBounds.high_sum
#print axioms SparseHalfSuite.ReplayBounds.integer_cell
#print axioms SparseHalfSuite.ReplayBounds.terminal_vector_matches

