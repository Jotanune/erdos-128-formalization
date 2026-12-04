import Main_ColoredPrimaryAssignment
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

theorem selected_none {α:Type} (items:List α) (key:α→Option Nat) (num:α→Int) (j:Nat)
    (miss:∀ x∈items,key x≠some j):incidence j (selected items key num)=0:=by
  rw [selected_price]
  induction items with
  | nil=>rfl
  | cons a t ih=>
    have h:=miss a (by simp)
    have z:=ih (fun x hx=>miss x (by simp [hx]))
    simpa [h] using z

theorem selected_one {α:Type} [DecidableEq α] (items:List α) (key:α→Option Nat) (num:α→Int)
    (j:Nat) (u:α) (hu:u∈items) (nd:items.Nodup)
    (unique:∀ x∈items,key x=some j→x=u):
    incidence j (selected items key num)=(if key u=some j then num u else 0):=by
  rw [selected_price]
  induction items with
  | nil=>contradiction
  | cons a t ih=>
    rw [List.nodup_cons] at nd
    rcases List.mem_cons.mp hu with head|tail
    · subst a
      have off:incidence j (selected t key num)=0:=selected_none t key num j (fun x hx h=>
        nd.1 ((unique x (by simp [hx]) h)▸hx))
      rw [selected_price] at off
      simp [off]
    · have h:key a≠some j:=fun pay=>nd.1 ((unique a (by simp) pay).symm▸tail)
      have found:=ih tail nd.2 (fun x hx=>unique x (by simp [hx]))
      simpa [h] using found

theorem bases_off (a:ColourSix) (j:Nat) (p:Primitive) (owner:ownerAxis axes0 j=some p)
    (off:∀ r,p≠.base r):incidence j (baseAtlas.labelled a)=0:=by
  rw [base_selected]
  apply selected_none
  intro r _ sel
  exact off r (Option.some.inj (owner.symm.trans (base_owns r a j sel)))

theorem geos_off (a:ColourSix) (j:Nat) (p:Primitive) (owner:ownerAxis axes0 j=some p)
    (off:∀ r s,p≠.geo r s):incidence j (geoAtlas.labelled a)=0:=by
  rw [geo_selected]
  apply selected_none
  intro rs hrs sel
  exact off _ _ (Option.some.inj (owner.symm.trans (geo_owns rs hrs a j sel)))

theorem simples_off (a:ColourSix) (j:Nat) (p:Primitive) (owner:ownerAxis axes0 j=some p)
    (off:∀ r,p≠.simple r):incidence j (sparseList ordinaryAtlas.rows (fun r=>r.num a))=0:=by
  apply absent_numerator
  intro mem
  obtain ⟨⟨k,f⟩,used,eq⟩:=List.mem_map.mp mem
  change k=j at eq
  subst k
  exact off _ (Option.some.inj (owner.symm.trans (ordinary_owns _ used)))

theorem scalar_owner : ownerAxis axes0 0=some .one:=by
  have check:=plain_geometry
  simp only [plainGeometry,Bool.and_eq_true] at check
  exact beq_iff_eq.mp check.1.2

theorem ordinary_parts (a:ColourSix) (j:Nat):incidence j (ordinaryAtlas.labelled a)=
    (if 0=j then 1 else 0)+incidence j (sparseList ordinaryAtlas.rows (fun r=>r.num a)):=by
  simp [OrdinaryAtlas.labelled,sparseList,incidence]

theorem constant_port (a:ColourSix):incidence 0 (primaryLabel a)=1:=by
  simp only [primaryLabel,incidence_append,ordinary_parts,bases_off a 0 .one scalar_owner (by simp),
    geos_off a 0 .one scalar_owner (by simp),simples_off a 0 .one scalar_owner (by simp)]
  norm_num

theorem simple_port (a:ColourSix) (j:Nat) (f:OrdinaryPrimitive) (entry:(j,f)∈ordinaryAtlas.rows):
    incidence j (primaryLabel a)=f.num a:=by
  have owner:=ordinary_owns (j,f) entry
  have neq:0≠j:=fun eq=>by rw [←eq,scalar_owner] at owner;cases owner
  rw [primaryLabel,incidence_append,incidence_append,ordinary_parts,if_neg neq,
    bases_off a j (.simple f) owner (by simp),geos_off a j (.simple f) owner (by simp),
    present_numerator _ _ _ f physical_axes.2.2.2.2.1 entry]
  simp
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.selected_none
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.selected_one
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.bases_off
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.geos_off
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.simples_off
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.scalar_owner
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_parts
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.constant_port
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.simple_port
