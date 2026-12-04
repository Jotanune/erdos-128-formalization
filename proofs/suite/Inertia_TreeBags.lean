import Inertia_VertexCover
open Finset
namespace SparseHalfSuite.TreeBags
noncomputable section
variable {I T : Type} [DecidableEq I] [PartialOrder T]

/-- Root the decomposition tree; the order is ancestry. The top of a vertex is the
first bag containing it. The interval field says precisely that its bags are connected. -/
structure Decomp (E : I→I→Prop) (T : Type) [PartialOrder T] where
  bag : T→Finset I
  depth : T→ℕ
  increase : StrictMono depth
  chain {i j b : T} (hi : i ≤ b) (hj : j ≤ b) : (i ≤ j) ∨ (j ≤ i)
  predecessor (t : T) : (∀ k, t ≤ k) ∨ (∃ p, p < t ∧ ∀ z, z < t → z ≤ p)
  top : I→T
  enters : ∀ i,i∈bag (top i)
  first : ∀ i b,i∈bag b → top i≤b
  interval : ∀ i {a b},top i≤a → a≤b → i∈bag b → i∈bag a
  edgeBag : ∀ i j,E i j → ∃ b,i∈bag b ∧ j∈bag b

/-- Deleting at most four sites cannot leave edges on both exclusive sides.
A boolean shore is a partition of the remaining vertices; values on the separator do not matter. -/
def Unsplit (E : I→I→Prop) : Prop := ∀ (s : Finset I) (left : I→Prop),s.card≤4 →
  (∀ i j,E i j → i∉s → j∉s → (left i ↔ left j)) →
  ∀ a b c d,E a b → E c d → a∉s → b∉s → c∉s → d∉s → left a → left b → ¬left c → ¬left d → False

variable [Fintype I]

theorem cover_bag {E : I→I→Prop} (de : Decomp E T) (small : ∀ t,(de.bag t).card≤5)
    (unsplit : Unsplit E) (nonempty : ∃ a b,E a b) :
    ∃ t,∀ i j,E i j → i∈de.bag t ∨ j∈de.bag t := by
  classical
  let anc (i j : I) := if de.top i≤de.top j then de.top i else de.top j
  have sep {i j} (ij : E i j) :
      anc i j≤de.top i ∧ anc i j≤de.top j ∧ (anc i j=de.top i ∨ anc i j=de.top j) := by
    obtain ⟨k,ik,jk⟩ := de.edgeBag i j ij
    have comp := de.chain (de.first _ _ ik) (de.first _ _ jk)
    by_cases h : de.top i≤de.top j
    · simp [anc,h,h]
    · simp [anc,h,comp.resolve_left h]
  let es := (univ : Finset (I×I)).filter (fun a=>E a.1 a.2)
  obtain ⟨a,b,ab⟩ := nonempty
  have yes : (a,b)∈es := mem_filter.mpr ⟨mem_univ _,ab⟩
  obtain ⟨seed,hs,big⟩ := exists_max_image es (fun v=>de.depth (anc v.1 v.2)) ⟨_,yes⟩
  let t := anc seed.1 seed.2
  have edge : E seed.1 seed.2 := (mem_filter.mp hs).2
  obtain ⟨l₁,l₂,first⟩ := sep edge
  have peak {i j} (ij : E i j) : de.depth (anc i j) ≤ de.depth t :=
    big (i,j) (mem_filter.mpr ⟨mem_univ _,ij⟩)
  refine ⟨t,fun i j ij=>?_⟩
  by_contra! absent
  let left (u : I) := t≤de.top u
  have deep u (lu : left u) (miss : u∉de.bag t) : t<de.top u :=
    lt_of_le_of_ne lu (fun eq=>miss (eq ▸ de.enters u))
  have excluded : ¬(left i ∧ left j) := by
    rintro ⟨li,lj⟩
    rcases (sep ij).2.2 with hi|hj
    · exact (not_lt_of_ge (peak ij)) (hi ▸ de.increase (deep i li absent.1))
    · exact (not_lt_of_ge (peak ij)) (hj ▸ de.increase (deep j lj absent.2))
  rcases de.predecessor t with root|⟨p,pt,parent⟩
  · exact excluded ⟨root _,root _⟩
  let s := de.bag p ∩ de.bag t
  have proper : s ⊂ de.bag t := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,?_⟩
    intro same
    have enters {u : I} (eq : t=de.top u) : False := by
      have inside : u∈de.bag t := eq ▸ de.enters u
      rw [←same] at inside
      have le := de.first _ _ (mem_inter.mp inside).1
      exact (not_le_of_gt pt) (eq ▸ le)
    exact first.elim enters enters
  have narrow : s.card≤4 := by have := card_lt_card proper;have := small t;omega
  have bridge {u v : I} {k : T} (uk : u∈de.bag k) (vk : v∈de.bag k)
      (lu : left u) (rv : ¬left v) : v∈s := by
    have tk := le_trans lu (de.first _ _ uk)
    have vt := (de.chain (de.first _ _ vk) tk).resolve_right rv
    have strict := lt_of_le_of_ne vt (fun eq=>rv eq.ge)
    have vp := parent _ strict
    exact mem_inter.mpr ⟨de.interval _ vp (pt.le.trans tk) vk,de.interval _ vt tk vk⟩
  have connected x y (xy : E x y) (xs : x∉s) (ys : y∉s) : left x ↔ left y := by
    obtain ⟨k,xk,yk⟩ := de.edgeBag x y xy
    exact ⟨fun lx=>Classical.byContradiction (fun ry=>ys (bridge xk yk lx ry)),
      fun ly=>Classical.byContradiction (fun rx=>xs (bridge yk xk ly rx))⟩
  have outSeed {u : I} (lu : left u) : u∉s := fun us=>
    (not_le_of_gt pt) (lu.trans (de.first _ _ (mem_inter.mp us).1))
  have outs {u : I} (h : u∉de.bag t) : u∉s := fun mem=>h (mem_inter.mp mem).2
  have ix := outs absent.1
  have jx := outs absent.2
  have iff' := connected i j ij ix jx
  exact unsplit s left narrow connected _ _ _ _ edge ij (outSeed l₁) (outSeed l₂) ix jx
    l₁ l₂ (fun li=>excluded ⟨li,iff'.mp li⟩) (fun lj=>excluded ⟨iff'.mpr lj,lj⟩)

end
end SparseHalfSuite.TreeBags
#print axioms SparseHalfSuite.TreeBags.cover_bag
