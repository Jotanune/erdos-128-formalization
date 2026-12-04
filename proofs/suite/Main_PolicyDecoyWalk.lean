import Main_PolicyDecoyReflection
import Main_PolicyDecoyOpening
import Main_PolicyDecoyRaw
import Main_PolicyDecoyStep
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem corrected_from_open_edge (d : R2Replay.Data) (p : Bool) (ps : List Proposal) (n : State)
    (size : d.graph.units.size=13) (pair : d.graph.units[11]! = d.graph.units[12]!) (adj : SwapGraph d.graph size p)
    (good : d.graph.valid=true) (safe : CheckSpread d)
    (ok : correctedTrace d ps (openedState d.graph p) true=some n) :
    ∃ y,FaceState d.graph n y ∧ CorrectedPath d ps (openedState d.graph p) (openedValue d.graph p) n y := by
  let s:=openedState d.graph p
  let x:=openedValue d.graph p
  have face:=opened_face d.graph p size pair good
  cases ps with
  | nil=>have e : s=n:=Option.some.inj ok;subst n;exact ⟨x,face,.nil _ _⟩
  | cons q qs=>
    change (correctedAdvance d s q true).bind (fun t=>correctedTrace d qs t false)=some n at ok
    cases start : correctedAdvance d s q true with
    | none=>simp [start] at ok
    | some k=>
      have mid (i) (hi : i∈s.active.toList) : x i=vertexWeight d.graph i/2:=by
        have small : i<11:=by simpa [s,openedState] using hi
        have ends : i≠fullTip p ∧ i≠idleTip p:=by cases p <;> simp [fullTip,idleTip] <;> omega
        simp [x,openedValue,ends]
      obtain ⟨z,kz,step⟩:=reflected_first_step d s k q x face mid (opened_reflection d p size pair adj good) good start
      obtain ⟨y,ny,path⟩:=corrected_walk_real d qs k n false z kz (fun h=>by contradiction) good safe (by simpa [start] using ok)
      exact ⟨y,ny,.cons step path⟩

def decoyBill (d : R2Replay.Data) (p corrected : Bool) (ps : List Proposal) (a b : ℕ) : Bool:=
  let s:=openedState d.graph p
  if corrected then
    match correctedTrace d ps s true with
    | some last=> match R2Replay.minLeaf d.graph last with
      | some k=>decide (k*b=4*d.graph.units.toList.sum^2*a)
      | none=>false
    | none=>false
  else
    match walk d.graph 1 ps s with
    | some last=>rawLeafBill d.graph last a b
    | none=>false

def DecoyCost (d : R2Replay.Data) (p corrected : Bool) (ps : List Proposal) (c : ℝ):Prop:=
  let s:=openedState d.graph p
  let x:=openedValue d.graph p
  FaceState d.graph s x ∧ ∃ (n : State) (y : ℕ→ℝ),FaceState d.graph n y ∧
    (if corrected then CorrectedPath d ps s x n y ∧ cheaperComplement d.graph y=c
     else CheaperPath d.graph 1 ps s x n y ∧ graphCost d.graph y=c)

theorem decoy_cost (d : R2Replay.Data) (p corrected : Bool) (ps : List Proposal) {a b : ℕ} (bp : 0<b)
    (size : d.graph.units.size=13) (pair : d.graph.units[11]! = d.graph.units[12]!) (adj : SwapGraph d.graph size p)
    (good : d.graph.valid=true) (safe : CheckSpread d) (ok : decoyBill d p corrected ps a b=true) :
    DecoyCost d p corrected ps ((a:ℝ)/b) := by
  let s:=openedState d.graph p
  let x:=openedValue d.graph p
  have face:=opened_face d.graph p size pair good
  refine ⟨face,?_⟩
  cases corrected
  · cases path : walk d.graph 1 ps s with
    | none=>simp [decoyBill,←show s=openedState d.graph p from rfl,path] at ok
    | some n=>
      have bill : rawLeafBill d.graph n a b=true:=by simpa [decoyBill,←show s=openedState d.graph p from rfl,path] using ok
      obtain ⟨y,ny,steps⟩:=cheaper_walk d.graph 1 ps s n x face good path
      exact ⟨n,y,ny,steps,raw_leaf_price d.graph n y ny bp good bill⟩
  · cases path : correctedTrace d ps s true with
    | none=>simp [decoyBill,←show s=openedState d.graph p from rfl,path] at ok
    | some n=>
      cases bill : R2Replay.minLeaf d.graph n with
      | none=>simp [decoyBill,←show s=openedState d.graph p from rfl,path,bill] at ok
      | some k=>
        have numeric : k*b=4*d.graph.units.toList.sum^2*a:=by simpa [decoyBill,←show s=openedState d.graph p from rfl,path,bill] using ok
        obtain ⟨y,ny,steps⟩:=corrected_from_open_edge d p ps n size pair adj good safe path
        refine ⟨n,y,ny,steps,(two_leaf_costs d.graph n y ny k good bill).symm.trans ?_⟩
        have nz : (0:ℝ)<d.graph.units.toList.sum:=by exact_mod_cast Nat.pos_of_ne_zero (valid_full_graph d.graph good).1
        apply (div_eq_div_iff (by positivity) (show (b:ℝ)≠0 by exact_mod_cast bp.ne')).mpr
        have eq : (k:ℝ)*b=4*(d.graph.units.toList.sum:ℝ)^2*a:=by exact_mod_cast numeric
        linarith only [eq]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.corrected_from_open_edge
#print axioms SparseHalfSuite.ReplayBounds.decoy_cost
