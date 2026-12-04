import Main_HistoricalAtomNeighbour
import Main_HistoricalAtomAttach
import Main_HistoricalAtomScalar
import Rigidity_ThreeBlocks
open Finset R3Spectral
namespace SparseHalfSuite.HeavyFibre
open Cuts Minimum PathStructure DegreeReduction FiniteRows TraceCut Completion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem heavy_fibre (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : V I}
    (hw : capacities w) (Z : Finset I) (v : I) (member : v∈Z) (iz : Independent E Z)
    (twins : ∀ i∈Z,∀ k,E i k ↔ E v k)
    (heavy : ∀ F, Independent E F → value w F≤2*value w Z) : beta (matrixOf E) w≤1/50 := by
  classical
  by_contra! bad
  let family:=(univ : Finset (Finset I)).filter (Independent E)
  obtain ⟨F,mem,mx⟩:=exists_max_image family (value w) (show family.Nonempty from ⟨Z,mem_filter.mpr ⟨mem_univ _,iz⟩⟩)
  let a:=value w F
  let p:=value w Z
  let H:=traceRow E univ v
  let h:=value w H
  let C:=(Z∪H)ᶜ
  let K:=matrixOf E
  let A:=1-p-h
  have iF:=(mem_filter.mp mem).2
  have maximal s (ind : Independent E s) : value w s≤a:=mx s (mem_filter.mpr ⟨mem_univ _,ind⟩)
  have ah : a<2/5:=independence_lt E sy ir tf hw bad (real_completion discrete_completion_proved) F iF
  have p0 : 0≤p:=sum_nonneg fun i _=>hw.1 i
  have h0 : 0≤h:=sum_nonneg fun i _=>hw.1 i
  have pp:=maximal Z iz
  have high : a/2≤p:=by change value w F/2≤value w Z;linarith only [heavy F iF]
  have h1 : h≤a:=maximal _ (trace_independent sy tf _ _)
  have ap : 0<A:=by dsimp only [A];change p≤a at pp;linarith
  have zh : Disjoint Z H:=disjoint_left.mpr fun j jz jh=>iz v member j jz (mem_filter.mp jh).2
  have zc : Disjoint Z C := disjoint_left.mpr fun j jz jc=>(mem_compl.mp jc) (mem_union_left _ jz)
  have sep i (iZ : i∈Z) j (jC : j∈C) : ¬ E i j:=fun edge=>(mem_compl.mp jC)
      (mem_union_right _ (show j∈H from mem_filter.mpr ⟨mem_univ _,(twins i iZ j).mp edge⟩))
  have cm : value w C=A := by
    have e:=sum_compl_add_sum (Z∪H) w
    rw [sum_union zh,hw.2] at e
    change (∑ i∈C,w i)+(p+h)=1 at e
    dsimp only [A];unfold value;linarith only [e]
  let r (i : I):=shore w C i/A
  have r0 i : 0≤r i:=div_nonneg (shore_nonneg hw _ i) ap.le
  have rs : (fun i=>A*r i)=shore w C := by funext i;dsimp [r];field_simp
  have law : capacities r := by
    refine ⟨r0,?_⟩
    simp only [r,div_eq_mul_inv,←sum_mul]
    rw [show (∑ i,shore w C i)=A by simpa [shore,value] using cm, mul_inv_cancel₀ ap.ne']
  have ctx : Context K w (shore w Z) r p A := by
    refine ⟨ap,shore_nonneg hw _,law,by simp [p,shore,value],?_,independent_zero w iz,?_⟩
    · intro i;rw [congrFun rs]
      by_cases z : i∈Z
      · simp [shore,z,show i∉C from fun j=>disjoint_left.mp zc z j]
      · by_cases c : i∈C <;> simp [shore,z,c,hw.1 i]
    · intro i j zi rj
      have z : i∈Z := by by_contra no;simp [shore,no] at zi
      have c : j∈C := by by_contra no;simp [r,shore,no] at rj
      simp [K,matrixOf,sep i z j c]
  let t:=energy K r
  have point i : A*row K r i≤a-p := by
    have bound:=trace_budget sy tf w maximal Z C iz zc sep i
    rw [←rs] at bound
    simpa only [row,mul_left_comm _ A,←mul_sum] using bound
  have avg:=sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (point i) (r0 i))
  simp_rw [mul_left_comm _ A,←mul_sum] at avg
  rw [←sum_mul,law.2,one_mul] at avg
  change A*form K r r≤a-p at avg
  have cost : 2*A*t≤a-p := by dsimp [t,energy,R4Rounding.cost];linarith only [avg]
  have nn i j : 0≤K i j:=by dsimp [K,matrixOf];split <;> norm_num
  have t0 : 0≤t:=div_nonneg (Deletion.nonnegative_form K nn r r r0 r0) (by norm_num)
  have aa : 0≤a:=p0.trans pp
  have cap:=scalar_cap aa ah.le high h1 ap rfl cost
  have tr:=Deletion.matrix_triangle E sy ir tf
  change p≤a at pp
  have uni:=uniform_bill tr.symmetry hw ctx (h:=h) (by linarith) (by linarith) rfl
  change beta K w≤t*(1/2-p)^2 at uni
  rcases uniform_or_dense aa ah.le high pp t0 cap uni with ok|⟨al,tl⟩
  · exact (not_lt_of_ge ok) bad
  have tlim : upper a≤1/4:=(div_le_iff₀ (show 0<4-6*a by linarith)).mpr (by linarith)
  have cheap:=dense_core sy ir tf law (t:=t) rfl tl (cap.trans tlim)
  obtain ⟨small,large⟩:=core_bills tr.symmetry hw ctx p0 (h:=h) (by linarith) (by linarith) rfl cheap
  exact (not_lt_of_ge (dense_envelope al.le ah.le high pp h0 h1 rfl tl.le cap small large)) bad

theorem heavy_atom (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : V I}
    (hw : capacities w) (v : I) (heavy : ∀ F,Independent E F→value w F≤2*w v) :
    beta (matrixOf E) w≤1/50 := by
  apply heavy_fibre sy ir tf hw {v} v (mem_singleton_self v)
  · intro i hi j hj;simp only [mem_singleton] at hi hj;subst i;subst j;exact ir v
  · intro i hi j;rw [mem_singleton.mp hi]
  · simpa only [value,sum_singleton] using heavy

end
end SparseHalfSuite.HeavyFibre
#print axioms SparseHalfSuite.HeavyFibre.heavy_fibre
#print axioms SparseHalfSuite.HeavyFibre.heavy_atom
