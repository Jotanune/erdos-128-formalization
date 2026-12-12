import Density.Account
import Even.Perms
import HostData.Plain8

/-! Each host sum has exactly 8! ordered terms. The covering host may be relabelled by any permutation. -/
namespace L128.Density
open Erdos128 Finset L128.Tariff
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


open L128.Bound23.Even (perms perms_equiv)
open L128.Host.Plain

def combine (x y : Option ℤ) : Option ℤ := do return (←x)+(←y)

def gather (ds : List ℕ) (f : ℕ → Option ℤ) : Option ℤ :=
  ds.foldr (fun i a=>combine (f i) a) (some 0)

theorem gather_sound (ds : List ℕ) {f : ℕ → Option ℤ} {g : ℕ → ℤ}
    (h : ∀ i x,f i=some x → x=g i) {z : ℤ} (hz : gather ds f=some z) :
    z=∑ i:Fin ds.length,g (ds.get i) := by
  induction ds generalizing z with
  | nil => simpa [gather] using hz.symm
  | cons i ds ih =>
    change combine (f i) (gather ds f)=some z at hz
    cases hf : f i with
    | none => simp [combine,hf] at hz
    | some x =>
      cases hg : gather ds f with
      | none => simp [combine,hf,hg] at hz
      | some y =>
        simp only [combine,hf,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at hz
        rw [←hz,h i x hf,ih hg]
        exact (Fin.sum_univ_succ (n:=ds.length) (fun j=>g ((i::ds).get j))).symm

def positions (g i : ℕ) : View :=
  fun j k=>Host.edge g (Host.atPos i j.val) (Host.atPos i k.val)

def orbit (f : Bill) (v : View) := ∑ σ : Order,f (fun i j=>v (σ i) (σ j))

def hostView (g : ℕ) : View := fun i j=>Host.edge g i.val j.val

theorem gathered {d : Kit} (hd : d.Ready) {g : ℕ} {z : ℤ}
    (h : gather perms (fun i=>d.fetch (positions g i))=some z) :
    z=orbit d.score (hostView g) := by
  obtain ⟨e,he⟩:=perms_equiv
  rw [gather_sound _ (g:=fun i=>d.score (positions g i)) (fun _ _=>Kit.fetch_score hd) h]
  apply Fintype.sum_equiv e
  intro i
  simp only [hostView,he]
  rfl

def graph (v : View) (h : Clean v) : SimpleGraph Rank where
  Adj i j := v i j=true
  symm := by intro i j e; exact (h.2.1 j i).trans e
  loopless := by intro i e; exact Bool.false_ne_true ((h.1 i).symm.trans e)

theorem triangle (v : View) (h : Clean v) : TriangleFree (graph v h) := by
  intro i j k e1 e2 e3
  exact Bool.false_ne_true ((h.2.2 i j k e1 e2).symm.trans e3)

theorem coverage (v : View) (h : Clean v) :
    ∃ (j : ℕ) (_ : j<book8.size) (σ : Order),
    (fun i k=>v (σ i) (σ k))=hostView (book8.get j) := by
  obtain ⟨j,hj,σ,_,he⟩:=cover8 (graph v h) ∅ (triangle v h) (fun _=>rfl) (fun i=>i)
  refine ⟨j,hj,σ,?_⟩
  funext i k
  exact Bool.eq_iff_iff.mpr (he i k).symm

theorem orbit_perm (f : Bill) (v : View) (σ : Order) :
    orbit f (fun i j=>v (σ i) (σ j))=orbit f v := by
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro x
  rfl

def Negative (f : Bill) := ∀ j, j<book8.size → orbit f (hostView (book8.get j))<0

theorem Negative.clean {f : Bill} (h : Negative f) {v : View} (hv : Clean v) :
    orbit f v < 0 := by
  obtain ⟨j,hj,σ,he⟩:=coverage _ hv
  rw [←orbit_perm f v σ,he]
  exact h j hj

end L128.Density
#print axioms L128.Density.gather_sound
#print axioms L128.Density.gathered
#print axioms L128.Density.coverage
#print axioms L128.Density.Negative.clean
