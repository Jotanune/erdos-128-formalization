import Main_RegionalTraces
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
open DegreeReduction FiniteRows Minimum PathStructure
noncomputable section
variable {I : Type} [DecidableEq I]

/-- Every proper separation of the induced graph has a crossing edge. -/
def connectedOn (E : I→I→Prop) (K : Finset I) : Prop :=
  ∀ C : Finset I,C⊆K → C.Nonempty → (K\C).Nonempty → ∃ a∈C,∃ b∈K\C,E a b

def common (E : I→I→Prop) (B : Finset I) (a b : I) := ∃ j∈B,E a j ∧ E b j

theorem crossing_overlap {E : I→I→Prop} (sy : Symmetric E) {A B : Finset I}
    (dis : Disjoint A B) (ia : Independent E A) (ib : Independent E B)
    (connected : connectedOn E (A∪B)) (S : Finset I) (sa : S⊆A)
    (sn : S.Nonempty) (an : (A\S).Nonempty) : ∃ a∈S,∃ b∈A\S, common E B a b := by
  classical
  let T := B.filter (fun j=>∃ a∈S,E a j)
  have tb : T⊆B := filter_subset _ _
  have sub : S∪T⊆A∪B := union_subset_union sa tb
  obtain ⟨v,hv⟩ := an
  have rest : ((A∪B)\(S∪T)).Nonempty := by
    refine ⟨v,mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hv).1,?_⟩⟩
    intro h;rcases mem_union.mp h with s|t
    · exact (mem_sdiff.mp hv).2 s
    · exact disjoint_left.mp dis (mem_sdiff.mp hv).1 (tb t)
  obtain ⟨j,hj,k,hk,e⟩ := connected _ sub (sn.mono (subset_union_left ..)) rest
  obtain ⟨ku,ko⟩ := mem_sdiff.mp hk
  rcases mem_union.mp hj with js|jt
  · rcases mem_union.mp ku with ka|kb
    · exact False.elim (ia j (sa js) k ka e)
    · exact False.elim (ko (mem_union_right _ (show k∈T from mem_filter.mpr ⟨kb,j,js,e⟩)))
  · rcases mem_union.mp ku with ka|kb
    · obtain ⟨_,a,ha,ej⟩ := mem_filter.mp jt
      exact ⟨a,ha,k,mem_sdiff.mpr ⟨ka,fun h=>ko (mem_union_left _ h)⟩,j,tb jt,ej,sy e⟩
    · exact False.elim (ib j (tb jt) k kb e)

omit [DecidableEq I] in theorem incident_of_common {E : I→I→Prop} [DecidableRel E] {B : Finset I} {a b : I} :
    common E B a b ↔ ¬Disjoint (traceRow E B a) (traceRow E B b) := by
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨j,jB,h,k⟩;exact ⟨j,mem_filter.mpr ⟨jB,h⟩,mem_filter.mpr ⟨jB,k⟩⟩
  · rintro ⟨j,h,k⟩;exact ⟨j,(mem_filter.mp h).1,(mem_filter.mp h).2,(mem_filter.mp k).2⟩

theorem trace_distance {E : I→I→Prop} [DecidableRel E] (sy : Symmetric E) (tf : TriangleFree E)
    {w : V I} (nn : ∀ i,0≤w i) {A B : Finset I} (dis : Disjoint A B)
    (ia : Independent E A) (ib : Independent E B) (con : connectedOn E (A∪B))
    (X : Finset I) {m ε : ℝ} (m0 : 0≤m) (ε0 : 0≤ε) (small : value w B≤3*m)
    (large : ∀ i∈A,m<value w (traceRow E B i))
    (lo : ∀ i∈A∪B,(value w X-ε)/2≤value w (traceRow E X i))
    {u a : I} (hu : u∈A) (ha : a∈A) :
    value w (traceRow E X a\traceRow E X u)≤3*ε := by
  classical
  let N := traceRow E B
  let T := traceRow E X
  have step {p q : I} (hp : p∈A) (close : common E B p q) :
      value w (T q\T p)≤ε := by
    obtain ⟨j,jB,pj,qj⟩ := close
    have d := trace_step sy tf nn X pj (sy qj)
    linarith only [d,lo p (mem_union_left _ hp),lo j (mem_union_right _ jB)]
  by_cases near : common E B u a
  · linarith only [step hu near,ε0]
  let S := A.filter (common E B u)
  have uu : common E B u u := by
    have ex : (N u).Nonempty := by
      by_contra! h
      have z : value w (N u)=0 := by rw [Finset.not_nonempty_iff_eq_empty.mp h];simp [value]
      linarith only [large u hu,z,m0]
    obtain ⟨j,h⟩ := ex
    exact ⟨j,(mem_filter.mp h).1,(mem_filter.mp h).2,(mem_filter.mp h).2⟩
  have us : u∈S := mem_filter.mpr ⟨hu,uu⟩
  have as' : a∈A\S := mem_sdiff.mpr ⟨ha,fun h=>near (mem_filter.mp h).2⟩
  obtain ⟨p,hp,q,hq,pq⟩ := crossing_overlap sy dis ia ib con S (filter_subset _ _) ⟨_,us⟩ ⟨_,as'⟩
  obtain ⟨pa,up⟩ := mem_filter.mp hp
  obtain ⟨qa,qn⟩ := mem_sdiff.mp hq
  have uq : ¬common E B u q := fun c=>qn (mem_filter.mpr ⟨qa,c⟩)
  have far : common E B q a := incident_of_common.mpr
    (triple_overlap nn (filter_subset _ _) (filter_subset _ _) (filter_subset _ _) small
      (large u hu) (large q qa) (large a ha)
      (not_not.mp (fun h=>uq (incident_of_common.mpr h)))
      (not_not.mp (fun h=>near (incident_of_common.mpr h))))
  have d1 := difference_chain nn (T a) (T q) (T u)
  have d2 := difference_chain nn (T q) (T p) (T u)
  linarith only [d1,d2,step hu up,step pa pq,step qa far]
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.crossing_overlap
#print axioms SparseHalfSuite.TraceCut.incident_of_common
#print axioms SparseHalfSuite.TraceCut.trace_distance

