import Rigidity_HexagonTwoSites
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon.Two
open Minimum PathStructure DegreeReduction ColourWalk
noncomputable section

theorem two_opposite_cost (g : WindowGraph) (w : V g.Sites) (law : capacities w) (pos : ∀ i,0<w i)
    (reg : ∀ i,row (matrixOf g.rel) w i=1/3) (high : ∀ U : Finset g.Sites,Independent g.rel U → value w U≤1/3)
    {t : Fin 6→g.Sites} {φ : g.Sites→Fin 9} (m : Classes g.rel t φ) (lab : ∀ i j,j∈near i ↔ g.rel (t i) (t j))
    (d : Fin 3) (off : ¬RealEdge g.rel φ d) (act₁ : RealEdge g.rel φ (d+1)) (act₂ : RealEdge g.rel φ (d+2)) :
    beta (matrixOf g.rel) w≤23/1152 := by
  classical
  have maxi:=exact_degree_maximal g.sym g.loopless g.tri w pos reg high
  have any (i : Fin 3) : Nonempty (Fibre φ (core i)) := by
    obtain ⟨z,h⟩:=hubs_real m maxi lab i;exact ⟨⟨z,h⟩⟩
  let z i:=Classical.choice (any i)
  have bands:=two_band_structure g.sym g.tri m w law pos reg high maxi z d off act₁ act₂
  obtain ⟨q,h,label,edge,ranks,bits⟩:=chart_sites g.sym g.tri m w pos reg high z bands act₁ act₂
  let v : Site→g.Sites:=Sum.elim (fun s=>t (index d s)) (Sum.elim q (fun k=>(h k).2.val))
  have group_eq (k : Hub) : (h k).1=group d k:=by rw [bands.colours (h k),ranks];rfl
  have hubs (k : Hub) : φ (h k).2.val=core (group d k):=(h k).2.property.trans (congrArg core (group_eq k))
  have tagEq (s : Site) : φ (v s)=tag d s:=by
    rcases s with s|p|k
    · exact m.rooted _
    · exact label _
    · exact hubs _
  have roots (s : Bool) (x : Site) : decide (index d s∈patterns (tag d x))=true ↔ g.rel (t (index d s)) (v x) := by
    rw [decide_eq_true_eq,←tagEq];exact m.trace _ _
  have symm (u v : g.Sites) : g.rel u v ↔ g.rel v u:=⟨fun e=>g.sym e,fun e=>g.sym e⟩
  have sides (p q' : Pair) : table d (.inr (.inl p)) (.inr (.inl q'))=true ↔ g.rel (q p) (q q') := by
    change (if p.1=q'.1 then p.2 != q'.2 else decide (completePair _ _))=true ↔ _
    by_cases same : p.1=q'.1
    · rw [if_pos same];rcases p with ⟨a,s⟩;rcases q' with ⟨b,t'⟩;change a=b at same;subst b
      cases s <;> cases t'
      · exact ⟨fun e=>by contradiction,fun e=>False.elim (g.loopless _ e)⟩
      · exact ⟨fun _=>edge a,fun _=>rfl⟩
      · exact ⟨fun _=>g.sym (edge a),fun _=>rfl⟩
      · exact ⟨fun e=>by contradiction,fun e=>False.elim (g.loopless _ e)⟩
    · rw [if_neg same,decide_eq_true_eq];constructor
      · intro comp;apply m.complete;simpa only [label] using comp
      · intro hit;apply between_pairs d p q' same
        simpa only [label] using m.edge _ _ hit
  have mixed (p : Pair) (k : Hub) : share p k=true ↔ g.rel (h k).2.val (q p) := by
    by_cases same : block d p.1=group d k
    · obtain ⟨s,rfl⟩:=disjoint_names d p k same
      rcases p with ⟨a,b⟩;apply Iff.trans _ (bits a s b).symm;cases a <;> cases b <;> cases s <;> decide
    · have empty : ∀ d (p : Pair) (h : Hub),block d p.1≠group d h → share p h=false := by decide
      have offShare:=empty d p k same
      have no : ¬g.rel (h k).2.val (q p):=by
        intro hit;have sep:=m.edge _ _ (g.sym hit);rw [label,hubs] at sep;exact foreign d p k same sep
      simp [offShare,no]
  have read (x y : Site) : table d x y=true ↔ g.rel (v x) (v y) := by
    rcases x with s|p|k
    · rcases y with u|p|k <;> exact roots s _
    · rcases y with s|p'|l
      · exact (roots s _).trans (symm _ _)
      · exact sides p p'
      · exact (mixed p l).trans (symm _ _)
    · rcases y with s|p|l
      · exact (roots s _).trans (symm _ _)
      · exact mixed p k
      · change decide (levelAdj _ _)=true ↔ g.rel (h k).2.val (h l).2.val
        rw [decide_eq_true_eq,←ranks,←ranks];exact (bands.edges _ _).symm
  exact ChvatalModel.Supports.induced_cost g.sym g.tri (fun i=>v (chart d i))
    (fun i j=>((charts d) i j).trans (read _ _)) w law pos reg
end
end SparseHalfSuite.Graphon.Hexagon.Two
#print axioms SparseHalfSuite.Graphon.Hexagon.Two.two_opposite_cost
