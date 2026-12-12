import ThirdHexSpine
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon
noncomputable section
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}


open Hexagon.Two ColourWalk
namespace Ground

/-- Two active opposite pairs already force the twelve-site witness.
A direct selection of the two opposite edges and the associated hub
points avoids assumptions on the degree above its lower endpoint. -/
theorem witness (base : Ground E w t φ) (d : Fin 3)
    (both : ∀ b,RealEdge E φ (Two.block d b)) : ContainsChvatal E := by
  let m:=base.atlas
  choose vq vh tags edge htags bits using fun b=>base.arms _ (both b)
  obtain ⟨mid,mark,access⟩:=base.bridge d both
  let q (p : Pair):=vq p.1 p.2
  let h : Hub→I:=Sum.elim mid (fun p=>vh p.1 p.2)
  have label (p : Pair) : φ (q p)=side (Two.block d p.1) p.2 := tags _ _
  have hubs (k : Hub) : φ (h k)=core (group d k):=by
    rcases k with s|⟨a,b⟩
    · rw [(parts d s).1]
      exact mark s
    · rw [names]
      exact htags a b
  have links (k l : Hub) : spine k l ↔ E (h k) (h l) := by
    rcases k with s|⟨a,b⟩ <;> rcases l with r|⟨c,e⟩
    · exact (iff_false_intro (base.same_hub d (mark s) (mark r))).symm
    · exact (access s c _ (htags c e)).symm
    · exact (access r a _ (htags a b)).symm.trans ⟨fun g=>base.sy g,fun g=>base.sy g⟩
    · change a≠c ↔ E (vh a b) (vh c e)
      refine ⟨fun ne=>base.joined _ _ (both a) (both c) (((parts d c).2.2 a).mpr ne)
        (htags a b) (htags c e),?_⟩
      rintro hit rfl
      exact base.same_hub _ (htags a b) (htags a e) hit
  let v : Site→I:=Sum.elim (fun s=>t (index d s)) (Sum.elim q h)
  have tagEq (s : Site) : φ (v s)=tag d s:=by
    rcases s with s|p|k
    · exact m.rooted _
    · exact label _
    · exact hubs _
  have roots (s : Bool) (x : Site) : decide (index d s∈patterns (tag d x))=true ↔ E (t (index d s)) (v x) := by
    rw [decide_eq_true_eq,←tagEq];exact m.trace _ _
  have symm (u v : I) : E u v ↔ E v u:=⟨fun e=>base.sy e,fun e=>base.sy e⟩
  have sides (p q' : Pair) : table d (.inr (.inl p)) (.inr (.inl q'))=true ↔ E (q p) (q q') := by
    change (if p.1=q'.1 then p.2 != q'.2 else decide (completePair _ _))=true ↔ _
    by_cases same : p.1=q'.1
    · rw [if_pos same];rcases p with ⟨a,s⟩;rcases q' with ⟨b,t'⟩;change a=b at same;subst b
      cases s <;> cases t'
      · exact ⟨fun e=>by contradiction,fun e=>False.elim (base.ir _ e)⟩
      · exact ⟨fun _=>edge a,fun _=>rfl⟩
      · exact ⟨fun _=>base.sy (edge a),fun _=>rfl⟩
      · exact ⟨fun e=>by contradiction,fun e=>False.elim (base.ir _ e)⟩
    · rw [if_neg same,decide_eq_true_eq];constructor
      · intro comp;apply m.complete;simpa only [label] using comp
      · intro hit;apply between_pairs d p q' same
        simpa only [label] using m.edge _ _ hit
  have mixed (p : Pair) (k : Hub) : share p k=true ↔ E (h k) (q p) := by
    by_cases same : Two.block d p.1=group d k
    · obtain ⟨s,rfl⟩:=disjoint_names d p k same
      rcases p with ⟨a,b⟩;apply Iff.trans _ (bits a s b).symm;cases a <;> cases b <;> cases s <;> decide
    · have empty : ∀ d (p : Pair) (h : Hub),Two.block d p.1≠group d h → share p h=false := by decide +kernel
      have offShare:=empty d p k same
      have no : ¬E (h k) (q p):=by
        intro hit;have sep:=m.edge _ _ (base.sy hit);rw [label,hubs] at sep;exact foreign d p k same sep
      simp [offShare,no]
  have read (x y : Site) : table d x y=true ↔ E (v x) (v y) := by
    rcases x with s|p|k
    · rcases y with u|p|k <;> exact roots s _
    · rcases y with s|p'|l
      · exact (roots s _).trans (symm _ _)
      · exact sides p p'
      · exact (mixed p l).trans (symm _ _)
    · rcases y with s|p|l
      · exact (roots s _).trans (symm _ _)
      · exact mixed p k
      · change decide (levelAdj _ _)=true ↔ E (h k) (h l)
        rw [decide_eq_true_eq,←level_path];exact links _ _
  exact ⟨fun i=>v (chart d i),fun i j=>((charts d) i j).trans (read _ _)⟩

theorem two_active [DecidableEq I] (base : Ground E w t φ) (d : Fin 3)
    (a : RealEdge E φ (d+1)) (b : RealEdge E φ (d+2)) :
    beta (matrixOf E) w≤23/1152 := by
  obtain ⟨v,hv⟩:=base.witness d (by intro i;cases i <;> assumption)
  exact chvatal_min_degree base.sy base.tf v hv w base.law base.pos base.low
end Ground

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.witness
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.two_active
