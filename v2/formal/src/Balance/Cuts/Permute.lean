import Balance.Cuts.Codes
import Balance.Cuts.Tariffs
import Balance.Cuts.Data

namespace L128.Balance.Cuts
open Erdos128 Flags Host Host.Plain
open scoped Classical
set_option maxHeartbeats 1300000

def trial (g d : ℕ) := invoice (fun i j => edge g (atPos d i.val) (atPos d j.val))
def tally (g : ℕ) := (codes.map (trial g)).sum

def check (l h : ℕ) : Bool :=
  each (h-l) fun i => tally (book7.get (l+i)) == costs (l+i)

def Covered (l h : ℕ) : Prop :=
  ∀ i,l ≤ i → i<h → tally (book7.get i)=costs i

theorem certify {l h : ℕ} (hc : check l h=true) : Covered l h := by
  intro i hi hu
  rw [check,each_iff] at hc
  have he := hc (i-l) (by omega)
  simpa only [Nat.add_sub_of_le hi,beq_iff_eq] using he

theorem join {l m h : ℕ} (p : Covered l m) (q : Covered m h) : Covered l h := by
  intro i hi hu
  rcases lt_or_ge i m with hm|hm
  · exact p i hi hm
  · exact q i hm hu

variable {V : Type*} {G : SimpleGraph V} {w : V → ℝ} {g d : ℕ} {x : Fin 7 → V}

theorem agrees (hr : Realizes G ∅ x g) (σ : Equiv.Perm (Fin 7))
    (hs : ∀ i,(σ i).val = atPos d i.val) :
    trial g d=invoice (observed G (fun j => x (σ j))) := by
  apply congrArg invoice
  ext i j
  apply Bool.eq_iff_iff.mpr
  rw [← hs i,← hs j,hr.2]
  simp only [observed,edgeTest,decide_eq_true_eq]

theorem sum_map (f : ℕ → ℤ) (ds : List ℕ) :
    ((ds.map f).sum:ℝ)=∑ i : Fin ds.length,(f (ds.get i):ℝ) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,Int.cast_add,ih]
    exact (Fin.sum_univ_succ (n:=ds.length) (fun i => (f ((d::ds).get i):ℝ))).symm

theorem matches_all (hr : Realizes G ∅ x g) :
    (tally g:ℝ)=∑ σ : Equiv.Perm (Fin 7),
      (invoice (observed G (fun i => x (σ i))):ℝ) := by
  obtain ⟨e,he⟩ := bijection exhaustive
  rw [tally,sum_map]
  exact Fintype.sum_equiv e _ _ fun i => congrArg Int.cast (agrees hr _ (he i))

variable [Fintype V]

theorem transfer (hc : Covered 0 107) (tf : TriangleFree G) (hw : Normalized w)
    (hd : ∀ i, weightedDegree G w i ≤ 1/3) (hn : ¬Three G w) :
    0 ≤ ∑ j ∈ Finset.range book7.size,(Balance.plain tf).P w j*(costs j:ℝ) := by
  rw [(Balance.plain tf).symmetrize w (fun x => (invoice (observed G x):ℝ)) _
    (fun i hi y hy => by rw [← hc i (Nat.zero_le i) hi]; exact matches_all hy)]
  exact mul_nonneg (Nat.cast_nonneg _) (physical tf hw hd hn)

end L128.Balance.Cuts
#print axioms L128.Balance.Cuts.transfer

