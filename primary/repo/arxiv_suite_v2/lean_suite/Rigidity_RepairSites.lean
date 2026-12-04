import Rigidity_FiniteThirdWindow
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

def WindowGraph.cloneSites (g : WindowGraph) (φ : g.Sites→g.Sites) : WindowGraph where
  predOrder:=g.predOrder
  adj i j:=g.adj (φ i) (φ j)
  sym:=fun {_ _} h=>g.sym h
  loopless:=fun i=>g.loopless (φ i)
  tri:=fun i j k=>g.tri (φ i) (φ j) (φ k)

theorem repair_site_degrees (g : WindowGraph) (w : V g.Sites) (hw : capacities w) (T : Finset g.Sites) (r : g.Sites) (good : r∉T)
    {d : ℝ} (low : ∀ i,i∉T → d≤row (matrixOf g.rel) w i) :
    let φ i:=if i∈T then r else i
    let G:=g.cloneSites φ
    ∀ i,d-value w T≤row (matrixOf G.rel) w i := by
  intro φ G i
  have fixed : φ i∉T:=by by_cases hi : i∈T <;> simp [φ,hi,good]
  have pay (j : g.Sites) : matrixOf g.rel (φ i) j*w j≤matrixOf G.rel i j*w j+(if j∈T then w j else 0) := by
    by_cases inside : j∈T
    · simp only [inside,if_true]
      have non : 0≤matrixOf G.rel i j*w j:=mul_nonneg (by simp [matrixOf];split <;> norm_num) (hw.1 j)
      have cap : matrixOf g.rel (φ i) j*w j≤w j:=by unfold matrixOf;split <;> simp [hw.1 j]
      linarith
    · have eq : matrixOf G.rel i j=matrixOf g.rel (φ i) j:=by
        change matrixOf g.rel (φ i) (φ j)=_;simp [φ,inside]
      simp [inside,eq]
  have total:=sum_le_sum (s:=univ) (fun j _=>pay j)
  rw [sum_add_distrib] at total
  have bill : (∑ j,if j∈T then w j else 0)=value w T:=by simp [value,←sum_filter]
  rw [bill] at total
  change row (matrixOf g.rel) w (φ i)≤row (matrixOf G.rel) w i+value w T at total
  linarith only [low _ fixed,total]

theorem repair_site_independence (g : WindowGraph) (w : V g.Sites) (hw : capacities w) (T : Finset g.Sites) (r : g.Sites)
    {a : ℝ} (high : ∀ S : Finset g.Sites,Independent g.rel S → value w S≤a) :
    let φ i:=if i∈T then r else i
    let G:=g.cloneSites φ
    ∀ S : Finset g.Sites,Independent G.rel S → value w S≤a+value w T := by
  classical
  intro φ G S stable
  have ok : Independent g.rel (S \ T) := by
    intro i hi j hj edge
    have l:=mem_sdiff.mp hi;have q:=mem_sdiff.mp hj
    apply stable i l.1 j q.1
    change g.rel (φ i) (φ j);simpa [φ,l.2,q.2] using edge
  have bound:=high _ ok
  have extra : value w (S∩T)≤value w T:=sum_le_sum_of_subset_of_nonneg inter_subset_right (fun k _ _=>hw.1 k)
  have total:=sum_sdiff (show S∩T⊆S from inter_subset_left) (f:=w)
  have eq : S \ (S∩T)=S \ T:=by ext x;simp only [mem_sdiff,mem_inter];tauto
  rw [eq] at total
  unfold value at bound extra ⊢
  linarith only [total,bound,extra]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.repair_site_degrees
#print axioms SparseHalfSuite.Graphon.repair_site_independence
