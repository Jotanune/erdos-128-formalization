import Main_ColoredCoverData
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.MaskCode
open Minimum Cuts PentagonGluing DegreeReduction

def Atlas.plain (a:Atlas) (r:Fin 1031):ColourSix:=((atN a.small r).testBit ∘ Fin.val,edges (atN a.graphs r))
def Atlas.owner (a:Atlas) (t:Fin 5927):Fin 1031:=⟨(atN a.owners t)%1031,Nat.mod_lt _ (by decide)⟩
def Atlas.marked (a:Atlas) (t:Fin 5927):MarkedSix:=(a.plain (a.owner t),(atN a.masks t).testBit ∘ Fin.val)

/-- Exhaustive three-stage factorization, first by the graph, then the shore,
then the independent auxiliary mark. All relabelings are actual bijections. -/
theorem Atlas.covers (b:Atlas) (p:b.permCheck=true) (A:b.firstCheck=true) (B:b.secondCheck=true)
    (C:b.thirdCheck=true) (a:MarkedSix) (legal:allowedIndependent a):
    ∃ t:Fin 5927,∃ e:Equiv.Perm (Fin 6),a=markedPull (b.marked t) e:=by
  let g:=graphMask a.1.2
  have eg i j:edges g i j=a.1.2 i j:=graph_at _ legal.1.1 legal.1.2.1 i j
  have tri:tf g:=by intro i j k;simpa only [eg] using legal.1.2.2.1 i j k
  obtain ⟨u,hu,e,edges₁⟩:=b.first p A g (encode_lt 15 _) tri
  let x:=encode 6 (fun i=>a.1.1 (e.symm i))
  have cx i:x.testBit (e i)=a.1.1 i:=by simpa only [x,Equiv.symm_apply_apply] using encode_at 6 (fun j=>a.1.1 (e.symm j)) (e i)
  obtain ⟨r,hr,f,color,edges₂⟩:=b.second p B u x hu (encode_lt 6 _)
  let q:=e.trans f
  have cq i:(atN b.small r).testBit (q i)=a.1.1 i:=(color (e i)).symm.trans (cx i)
  have eq i j:edges (atN b.graphs r) (q i) (q j)=a.1.2 i j:=
    (edges₂ (e i) (e j)).symm.trans ((edges₁ i j).symm.trans (eg i j))
  let m:=encode 6 (fun i=>a.2 (q.symm i))
  have cm i:m.testBit (q i)=a.2 i:=by simpa only [m,Equiv.symm_apply_apply] using encode_at 6 (fun j=>a.2 (q.symm j)) (q i)
  have admissible:goodMark (atN b.graphs r) (atN b.small r) m:=by
    constructor
    · intro i;obtain ⟨j,rfl⟩:=q.surjective i
      simpa only [cm,cq] using legal.1.2.2.2 j
    · intro i j;obtain ⟨s,rfl⟩:=q.surjective i;obtain ⟨t,rfl⟩:=q.surjective j
      simpa only [cm,eq] using legal.2 s t
  obtain ⟨t,ht,ow,k,color₃,edges₃,mark₃⟩:=b.third p C r m hr (encode_lt 6 _) admissible
  let t':Fin 5927:=⟨t,ht⟩
  have own:(b.owner t').val=r:=by simp only [owner,t',ow,Nat.mod_eq_of_lt hr]
  refine ⟨t',q.trans k,?_⟩
  apply Prod.ext
  · apply Prod.ext
    · funext i
      change a.1.1 i=(atN b.small (b.owner t').val).testBit (k (q i))
      rw [own,←color₃, cq]
    · funext i j
      change a.1.2 i j=edges (atN b.graphs (b.owner t').val) (k (q i)) (k (q j))
      rw [own,←edges₃,eq]
  · funext i
    change a.2 i=(atN b.masks t).testBit (k (q i))
    rw [←mark₃,cm]

theorem archived_cover (a:MarkedSix) (ok:allowedIndependent a):
    ∃ t:Fin 5927,∃ p:Equiv.Perm (Fin 6),a=markedPull (archive.marked t) p:=
  archive.covers permutations_valid uncolored_cover colored_cover marked_cover a ok

theorem common_physical_law {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (sy:Symmetric E) (ir:Irreflexive E) (tf:PathStructure.TriangleFree E) (S:Finset I) (w:R3Spectral.V I)
    (hw:capacities w):
    ∃ assign : (Fin 6→I)→Fin 5927,
      let key:=archive.owner ∘ assign
      let π:=typeMass (sample w 6) key
      let ν:=typeMass (sample w 6) assign
      capacities π ∧ capacities ν ∧
      (∀ h : Fin 1031→ℝ,average π h=average ν (h ∘ archive.owner)) ∧
      (∀ h : ColourSix→ℝ,average π (fun k=>featureMean h (archive.plain k))=average (sample w 6) (fun u=>h (observation E S u))) ∧
      (∀ h : MarkedSix→ℝ,average ν (fun m=>markedMean h (archive.marked m))=average (sample w 6) (fun u=>h (markObservation E S (majorityMark (matrixOf E) w S) u))) ∧
      ∀ (f : PlainType 5→ℝ) (g : PlainType 4→ℝ),
        average π (fun k=>featureMean (fun a=>f (trimType a)) (archive.plain k))=average (sample w 5) (fun u=>f (observation E S u)) ∧
        average π (fun k=>featureMean (fun a=>g (trimType (trimType a))) (archive.plain k))=average (sample w 4) (fun u=>g (observation E S u)) :=
  simultaneous_tables E S (majorityMark (matrixOf E) w S) w hw archive.plain archive.marked archive.owner
    (fun _=>rfl) (independent_draw_cover E sy ir tf S w hw archive.marked archived_cover)

end SparseHalfSuite.ColoredCuts.MaskCode
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.Atlas.covers
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.archived_cover
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.common_physical_law
