import Main_PolicyCorrectedGroetzsch
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

structure SpectralStart where
  proposal : Proposal
  plus : Bool
  hit : ℕ

def startProgram (g : Graph) (s : State) (p : SpectralStart) : Option State:=do
  let (v,flat)←direction g s 4 p.proposal
  guard (!flat)
  endpoint g s (if p.plus then v else v.map Box.neg) p.hit

def signed (p : Bool) (x : ℝ):=if p then x else -x

structure StartStep (g : Graph) (p : SpectralStart) (s n : State) (x y : ℕ→ℝ) : Prop where
  ray : ∃ (d : V (Fin s.active.size)) (τ : ℝ),RealDirection g s 4 p.proposal x d ∧
    (∑ i,d i)=0 ∧ 0<τ ∧ y=(fun i=>x i+τ*signed p.plus (liftDirection s.active d i)) ∧
    p.hit∈s.active.toList ∧ n.active=s.active.filter (· != p.hit) ∧ (y p.hit=0 ∨ y p.hit=vertexWeight g p.hit)

theorem signed_face (g : Graph) (s n : State) (p : Bool) (hit : ℕ) (x : ℕ→ℝ) (face : FaceState g s x)
    (mass : g.units.toList.sum≠0) (v : Vec) (d : V (Fin s.active.size)) (read : VecTruth v d)
    (zero : (∑ i,d i)=0) (next : endpoint g s (if p then v else v.map Box.neg) hit=some n) :
    ∃ τ : ℝ,0<τ ∧ FaceState g n (fun i=>x i+τ*signed p (liftDirection s.active d i)) := by
  let U:=s.active
  let h:=liftDirection U d
  have membership (k : Fin U.size) : labelAt U k∈U.toList := List.getElem_mem (l:=U.toList) (by exact k.isLt)
  have tangent : (∑ i : Fin g.units.size,h i.val)=0 := (lift_charge g U d (fun k=>face.indices _ (membership k))).trans zero
  have value (k : ℕ) (hk : k<U.size) : h (U[k]!)=d ⟨k,hk⟩ := by
    rw [getElem!_pos U k hk];exact lift_active U face.distinct d ⟨_,hk⟩
  have off (i : ℕ) (_ : i<g.units.size) (no : i∉U.toList) : h i=0:=lift_inactive U d no
  cases p
  · have neg:=opposite_boxes v d read
    have move:=face_endpoint g s n _ hit x (fun i=>-h i) mass face
      (fun k hk=>by change Encloses _ (-(h U[k]!));rw [value k hk];exact neg.2 ⟨k,hk⟩)
      (fun i hi none=>by change -h i=0;rw [off i hi none,neg_zero])
      (by rw [sum_neg_distrib,tangent,neg_zero]) next
    exact ⟨_,move⟩
  · have move:=face_endpoint g s n v hit x h mass face (fun k hk=>(value k hk).symm ▸ read.2 ⟨k,hk⟩) off tangent next
    exact ⟨_,move⟩

theorem start_step_real (g : Graph) (p : SpectralStart) (s n : State) (x : ℕ→ℝ) (face : FaceState g s x)
    (good : g.valid=true) (ok : startProgram g s p=some n) : ∃ y,FaceState g n y ∧ StartStep g p s n x y := by
  cases move : direction g s 4 p.proposal with
  | none=>simp [startProgram,move] at ok
  | some out=>
    rcases out with ⟨v,flat⟩
    cases flat
    swap
    · simp [startProgram,move] at ok;cases ok
    have next : endpoint g s (if p.plus then v else v.map Box.neg) p.hit=some n := by simpa [startProgram,move] using ok
    obtain ⟨d,enc,zero,choice⟩:=real_direction_exists g s 4 p.proposal _ x face good move
    obtain ⟨τ,pt,paid⟩:=signed_face g s n p.plus p.hit x face (valid_full_graph g good).1 v d enc zero next
    let y i:=x i+τ*signed p.plus (liftDirection s.active d i)
    obtain ⟨index,_,_,_,act,_⟩:=passed_endpoint _ _ _ _ _ next
    have mem : p.hit∈s.active.toList:=List.idxOf_lt_length_iff.mp (by simpa [indexOfSite] using index)
    have absent : p.hit∉n.active.toList:=by simp [act]
    have wall:=paid.fixed p.hit (face.indices _ mem) absent
    have boundary : y p.hit=0 ∨ y p.hit=vertexWeight g p.hit:=by
      change y p.hit=(if n.high[p.hit]! then vertexWeight g p.hit else 0) at wall
      split at wall <;> first | exact Or.inl wall | exact Or.inr wall
    exact ⟨y,paid,⟨d,τ,choice,zero,pt,rfl,mem,act,boundary⟩⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.signed_face
#print axioms SparseHalfSuite.ReplayBounds.start_step_real
