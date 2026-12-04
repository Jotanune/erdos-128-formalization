import Main_PolicyPhysicalWalk
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def integerPrice (g : Graph) (s : State) (i : ℕ) :=
  (List.range g.units.size).foldl (fun t j=>if s.high[j]! && g.adj i j then t+g.units[j]! else t) 0

def frozenPrice (g : Graph) (s : State) (i : ℕ) :=
  ∑ j : Fin g.units.size,if s.high[j.val]! && g.adj i j.val then vertexWeight g j.val else 0

theorem frozen_exact (g : Graph) (s : State) (i : ℕ) :
    frozenPrice g s i=(integerPrice g s i:ℝ)/(g.units.toList.sum:ℝ) := by
  let price (j : ℕ):=if s.high[j]! && g.adj i j then g.units[j]! else 0
  have fold (l : List ℕ) (t : ℕ) :
      l.foldl (fun m j=>if s.high[j]! && g.adj i j then m+g.units[j]! else m) t=t+(l.map price).sum := by
    induction l generalizing t with
    | nil=>simp
    | cons j l ih=>
      simp only [List.foldl_cons,List.map_cons,List.sum_cons]
      rw [ih]
      unfold price
      cases h : s.high[j]! && g.adj i j <;> simp only [h,if_true,Bool.false_eq_true,if_false,zero_add,add_assoc]
  have cost : integerPrice g s i=((List.range g.units.size).map price).sum := by unfold integerPrice;rw [fold,zero_add]
  have vals (j : Fin g.units.size) : (if s.high[j.val]! && g.adj i j.val then vertexWeight g j.val else 0)=
      (price j.val:ℝ)/(g.units.toList.sum:ℝ) := by
    unfold price vertexWeight
    cases mask : s.high[j.val]! && g.adj i j.val <;> simp only [mask,if_true,Bool.false_eq_true,if_false,Nat.cast_zero,zero_div]
  unfold frozenPrice;rw [cost]
  simp_rw [vals,div_eq_mul_inv]
  rw [←sum_mul,Fin.sum_univ_eq_sum_range (fun j=>(price j:ℝ)),←list_range_sum]
  simp [List.map_map,Function.comp_def]

theorem flat_rows (g : Graph) (s : State) (flat : flatActive g s=true) :
    ∀ i j : Fin s.active.size,(g.adj s.active[i.val]! s.active[j.val]!)=false := by
  let A:=activeMatrix g s.active
  have yes : A.toList.all (fun r=>r.all (fun v=>v==z))=true := by simpa [flatActive,A] using flat
  intro i j
  have ir : i.val<A.size := by simp [A,activeMatrix,makeM]
  let r:=A[i.val]
  have rr:=List.all_eq_true.mp yes r (List.getElem_mem (l:=A.toList) (by exact ir))
  have mem : j.val<r.size := by simp [r,A,activeMatrix,makeM,makeV,i.isLt,j.isLt]
  have item : (r[j.val]==z)=true := by
    have lookup : r.toList.all (fun v=>v==z)=true := by simpa using rr
    exact List.all_eq_true.mp lookup _ (List.getElem_mem (l:=r.toList) (by exact mem))
  have eq : (atM A i.val j.val==z)=true := by simpa [atM,SpectralReplay.get,ir,mem,r] using item
  change (atM (makeM _ _) i.val j.val==z)=true at eq
  rw [matrix_entry _ _ _ _ i.isLt j.isLt] at eq
  cases h : g.adj s.active[i.val]! s.active[j.val]!
  · rfl
  · rw [h] at eq
    simp only [if_true,show (one==z)=false by decide +kernel] at eq
    cases eq

theorem physical_frozen_price (g : Graph) (s : State) (x : ℕ→ℝ) (truth : FaceState g s x)
    (flat : flatActive g s=true) (i : Fin s.active.size) (hi : s.active[i.val]!<g.units.size) :
    row (fullAdj g) (fun j=>x j.val) ⟨s.active[i.val]!,hi⟩=frozenPrice g s s.active[i.val]! := by
  unfold row frozenPrice
  apply sum_congr rfl;intro j _
  by_cases free : j.val∈s.active.toList
  · obtain ⟨k,hk,eq⟩:=List.getElem_of_mem free
    have kn : k<s.active.size := by simpa using hk
    have lab : (s.active[k]!)=j.val := by simpa [getElem!_pos s.active k kn] using eq
    have edge:=flat_rows g s flat i ⟨k,kn⟩
    change (g.adj s.active[i.val]! s.active[k]!)=false at edge
    rw [lab] at edge
    change (if g.adj s.active[i.val]! j.val then (1:ℝ) else 0)*x j.val=_
    rw [edge];simp
  · have hp:=truth.fixed j.val j.isLt free
    change (if g.adj s.active[i.val]! j.val then (1:ℝ) else 0)*x j.val=_
    rw [hp]
    cases flag : s.high[j.val]! <;> cases edge : g.adj s.active[i.val]! j.val <;> simp
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.frozen_exact
#print axioms SparseHalfSuite.ReplayBounds.flat_rows
#print axioms SparseHalfSuite.ReplayBounds.physical_frozen_price

