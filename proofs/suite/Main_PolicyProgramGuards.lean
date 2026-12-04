import Main_PolicyProgramTrial
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem point_trials (p : Proposal) (flag : Bool) :
    ∀ b∈(trialVector p flag).toList,b.lo=b.hi := by
  let v:=p.trial.map Box.raw
  have rawPoint : ∀ b∈v.toList,b.lo=b.hi := by
    intro b hb
    obtain ⟨i,hi,eq⟩:=List.getElem_of_mem hb
    subst b
    simp [v,Box.raw]
  have sumPoint : (sumV v).lo=(sumV v).hi := by
    rw [(sum_endpoints v).1,(sum_endpoints v).2]
    have eq : v.toList.map Box.lo=v.toList.map Box.hi :=
      List.map_congr_left (fun b hb=>rawPoint b hb)
    rw [eq]
  cases flag with
  | true=>exact rawPoint
  | false=>
    intro b hb
    change b∈(v.push (sumV v).neg).toList at hb
    simp only [Array.toList_push,List.mem_append,List.mem_singleton] at hb
    rcases hb with old|new
    · exact rawPoint b old
    · subst b;change -(sumV v).hi= -(sumV v).lo;rw [sumPoint]

theorem read_member (a : Vec) (i : ℕ) (h : i<a.size) : SpectralReplay.get a i∈a.toList := by
  simp only [SpectralReplay.get,getElem?_pos a i h,Option.getD_some]
  change a.toList[i]∈a.toList
  exact List.getElem_mem _

theorem guard_mobility (d : Vec) (ok : d.all (fun a=>a.lo>0 && a.hi≤unitScale)=true)
    (i : ℕ) (h : i<d.size) : 0<(SpectralReplay.get d i).lo ∧ (SpectralReplay.get d i).hi≤unitScale := by
  have p : d.toList.all (fun a=>a.lo>0 && a.hi≤unitScale)=true := by simpa using ok
  have item:=List.all_eq_true.mp p _ (read_member d i h)
  simpa using item

theorem guard_survival {n : ℕ} (v : Vec) (r : ℤ) (size : v.size=n)
    (ok : v.any (fun a=>a.mag>r)=true) : ∃ i : Fin n,r<(SpectralReplay.get v i.val).mag := by
  have p : v.toList.any (fun a=>a.mag>r)=true := by simpa using ok
  obtain ⟨b,hb,gt⟩:=List.any_eq_true.mp p
  obtain ⟨j,hj,eq⟩:=List.getElem_of_mem hb
  have jv : j<v.size := by simpa using hj
  refine ⟨⟨j,size ▸ jv⟩,?_⟩
  have h : SpectralReplay.get v j=b := by simpa [SpectralReplay.get,jv] using eq
  simpa [h] using of_decide_eq_true gt

theorem fourth_mobility (U : Array ℕ) (f w D : Vec) (size : w.size=U.size) :
    activeMobility U f w D 4=w := by
  change makeV U.size (fun j=>SpectralReplay.get w j)=w
  rw [←size,read_all]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.point_trials
#print axioms SparseHalfSuite.ReplayBounds.read_member
#print axioms SparseHalfSuite.ReplayBounds.guard_mobility
#print axioms SparseHalfSuite.ReplayBounds.guard_survival
#print axioms SparseHalfSuite.ReplayBounds.fourth_mobility

