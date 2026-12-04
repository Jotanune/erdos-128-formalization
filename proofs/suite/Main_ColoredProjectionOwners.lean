import Main_ColoredSmallOrbitData
import Main_ColoredBaseKindsData
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

/-- The extension is projected onto the very flag used in the original
linear objective. The four-site and five-site lookup rows are different. -/
def prefixOwner {n:Nat} (flag:Nat) (a:ColourData n):Option Nat:=do
  let row←baseAtlas.rows[flag]?
  key row (flagCode a)

def ownerCheck {n:Nat} (s:SmallAtlas n) (hn:0<n) (flag:Nat):Bool:=
  bounded s.owner.size (fun t=>bounded n.factorial (fun p=>
    prefixOwner flag ((auxPull (s.rep t) (s.fwd hn p)).1)==some (atN s.owner t)))

theorem projection_owners : ownerCheck lower5 (by decide) 1=true ∧ ownerCheck lower4 (by decide) 0=true:=by native_decide

theorem physical_prefix_owner {n:Nat} (s:SmallAtlas n) (hn:0<n) (ps:s.perms hn=true) (rk:rankCheck s hn=true)
    (flag:Nat) (ok:ownerCheck s hn flag=true) (a:AuxMask n) (t:Fin s.owner.size)
    (p:Equiv.Perm (Fin n)) (represented:a=auxPull (s.rep t) p):
    prefixOwner flag a.1=some (atN s.owner t):=by
  obtain ⟨i,eq⟩:=(lowerEnumeration s hn ps rk).surjective p
  subst p
  rw [represented]
  exact beq_iff_eq.mp (((bounded_iff _ _).mp (((bounded_iff _ _).mp ok) t t.isLt)) i i.isLt)

theorem projection_owner_5 (a:AuxMask 5) (valid:legalAux a) (core:noMarkedPentagon a):
    ∃ t:Fin lower5.owner.size,∃ p:Equiv.Perm (Fin 5),a=auxPull (lower5.rep t) p ∧
        prefixOwner 1 a.1=some (atN lower5.owner t):=by
  obtain ⟨t,p,h⟩:=lower5_cover a valid core
  exact ⟨t,p,h,physical_prefix_owner lower5 (by decide) smaller_orbits.1 rank5 1 projection_owners.1 a t p h⟩

theorem projection_owner_4 (a:AuxMask 4) (valid:legalAux a):
    ∃ t:Fin lower4.owner.size,∃ p:Equiv.Perm (Fin 4),a=auxPull (lower4.rep t) p ∧
        prefixOwner 0 a.1=some (atN lower4.owner t):=by
  obtain ⟨t,p,h⟩:=lower4_cover a valid
  exact ⟨t,p,h,physical_prefix_owner lower4 (by decide) smaller_orbits.2.2.2.1 rank4 0 projection_owners.2 a t p h⟩
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projection_owners
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.physical_prefix_owner
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projection_owner_5
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projection_owner_4
