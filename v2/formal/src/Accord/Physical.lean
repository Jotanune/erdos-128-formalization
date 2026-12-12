import Accord.Texture

/- At an ordered pair of distinct slots the remaining six positions
carry an arbitrary nonnegative observable. The edge at that pair has
conditional mean ρ. No distinctness of the sampled sites is required. -/
namespace L128.Bound23.Lanes.Accord
open Erdos128 Host Host.Plain Flags Universal Universal.Terminal
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type*} {G : SimpleGraph V} {w : V → ℝ} {a b : Pos} {q k : ℕ}

def toPos (i : ℕ) : Pos := ⟨i%8,Nat.mod_lt _ (by decide)⟩
theorem toPos_val (i : Pos) : toPos i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def sample (G : SimpleGraph V) (x : Pos → V) : Adj := fun i j =>
  decide (G.Adj (x (toPos i)) (x (toPos j)))

theorem sample_eq (G : SimpleGraph V) (x : Pos → V) (i j : Pos) :
    sample G x i j = decide (G.Adj (x i) (x j)) := by
  rw [sample,toPos_val,toPos_val]

theorem sample_perm (G : SimpleGraph V) (x : Pos → V) (σ : Equiv.Perm Pos) :
    Aligned (sample G x) (sample G (fun i => x (σ i))) σ := by
  intro i j
  rw [sample_eq,sample_eq]

theorem sample_host {x : Pos → V} {g : ℕ} (H : Realizes G ∅ x g) :
    Aligned (sample G x) (edge g) (Equiv.refl Pos) := by
  intro i j
  rw [sample_eq,Equiv.refl_apply,Equiv.refl_apply]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,H.2])

theorem equal_on_six {x y : Pos → V} (hx : ∀ i : Fin 6, x (i.castAdd 2) = y (i.castAdd 2)) :
    Aligned (erase (sample G x) 6 7) (erase (sample G y) 6 7) (Equiv.refl Pos) := by
  intro i j
  have he (k : Pos) (hk : k.val < 6) : x k = y k := hx ⟨k.val,hk⟩
  simp only [erase,Equiv.refl_apply,sample_eq,Bool.or_eq_true,beq_iff_eq]
  split_ifs with h
  · rfl
  · rw [he i (by omega),he j (by omega)]

def datum (G : SimpleGraph V) (q k : ℕ) (u : Fin 6 → V) : ℝ :=
  digit (packet q (sample G (Fin.append u (fun _ : Fin 2 => u 0))) false 6 7) k

def twoEdge (G : SimpleGraph V) (v : Fin 2 → V) : ℝ :=
  if G.Adj (v 0) (v 1) then 1 else 0

def testPair (G : SimpleGraph V) (q k : ℕ) (joint : Bool) (a b : Pos) (x : Pos → V) : ℝ :=
  digit (packet q (sample G x) joint a b) k

theorem pair6 (G : SimpleGraph V) (q k : ℕ) (x : Pos → V) :
    testPair G q k false 6 7 x = datum G q k (Flags.first 2 x) := by
  let y : Pos → V := Fin.append (Flags.first 2 x : Fin 6 → V) (fun _ : Fin 2 => x 0)
  have he : ∀ i : Fin 6, x (i.castAdd 2) = y (i.castAdd 2) := fun i => by
    rw [show y = Fin.append (Flags.first 2 x : Fin 6 → V) (fun _ : Fin 2 => x 0) from rfl,
      Fin.append_left]
    rfl
  change (digit (token q (texture (erase (sample G x) 6 7))) k:ℝ) =
    (digit (token q (texture (erase (sample G y) 6 7))) k:ℝ)
  rw [(equal_on_six (G:=G) he).texture_eq]

theorem pair8 (G : SimpleGraph V) (q k : ℕ) (x : Pos → V) :
    testPair G q k true 6 7 x = datum G q k (Flags.first 2 x) * twoEdge G (Flags.last 6 x) := by
  rw [← pair6]
  change testPair G q k true 6 7 x =
    testPair G q k false 6 7 x * (if G.Adj (x 6) (x 7) then 1 else 0)
  by_cases h : G.Adj (x 6) (x 7)
  · have H : sample G x 6 7 = true := (sample_eq G x 6 7).trans (decide_eq_true h)
    simp [testPair,packet,H,h]
  · have H : sample G x 6 7 = false := (sample_eq G x 6 7).trans (decide_eq_false h)
    simp [testPair,packet,H,h,digit]

theorem place (h : a ≠ b) : ∃ σ : Equiv.Perm Pos, σ 6 = a ∧ σ 7 = b := by
  let s := Equiv.swap (6:Pos) a
  refine ⟨s.trans (Equiv.swap (s 7) b),?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap (s 7) b (s 6) = a
  have hs : s 6 = a := Equiv.swap_apply_left _ _
  rw [Equiv.swap_apply_of_ne_of_ne (s.injective.ne (by decide : (6:Pos) ≠ 7)) (hs ▸ h : s 6 ≠ b),hs]

variable [Fintype V]

theorem pair_shift (G : SimpleGraph V) (w : V → ℝ) (q k : ℕ) (joint : Bool) (h : a ≠ b) :
    lawMean (iid w 8) (testPair G q k joint a b) =
    lawMean (iid w 8) (testPair G q k joint 6 7) := by
  obtain ⟨σ,rfl,rfl⟩ := place h
  rw [← exchange w (testPair G q k joint 6 7) σ]
  exact congrArg (lawMean (iid w 8)) (funext fun x => by
    unfold testPair
    rw [(sample_perm G x σ).packet_eq])

theorem twoEdge_mean (G : SimpleGraph V) (hw : Normalized w) :
    lawMean (iid w 2) (twoEdge G) = density G w := by
  rw [peel (n:=1)]
  simp_rw [peel (n:=0)]
  simp only [twoEdge,Fin.cons_zero,show (1:Fin 2) = (0:Fin 1).succ by rfl,Fin.cons_succ,
    lawMean_const (normalized_iid hw _)]
  simp only [density,energy,lawMean,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  ring

theorem conditional_pair (G : SimpleGraph V) (hw : Normalized w) (q k : ℕ) (i j : Pos) :
    lawMean (iid w 8) (testPair G q k true i j) =
    density G w * lawMean (iid w 8) (testPair G q k false i j) := by
  by_cases h : i = j
  · subst j
    simp [testPair,packet,digit,lawMean]
  rw [pair_shift G w q k true h,pair_shift G w q k false h]
  simp only [funext (pair8 G q k),funext (pair6 G q k)]
  rw [disjoint w (datum G q k) (twoEdge G),project hw (datum G q k) 2,twoEdge_mean G hw,mul_comm]

def observed (q k : ℕ) (joint : Bool) (i : ℕ) : ℝ :=
  digit (histogram q (edge (book8.get i)) joint) k

theorem to_graph (tf : TriangleFree G) (w : V → ℝ) (q : ℕ) (hk : k < 40) (joint : Bool) :
    ∑ i ∈ Finset.range book8.size, (plain tf).P w i * observed q k joint i =
      ∑ a : Pos, ∑ b : Pos, lawMean (iid w 8) (testPair G q k joint a b) := by
  let c := plain tf
  have point (x : Pos → V) : observed q k joint (c.idx x) =
      ∑ a : Pos, ∑ b : Pos, testPair G q k joint a b x := by
    have H := (sample_perm G x (c.perm x)).histogram_eq q joint
    have J := (sample_host (c.exactGraph x)).histogram_eq q joint
    rw [observed,← J,← H,histogram_digit hk]
    rfl
  rw [Chart.average]
  change lawMean (iid w 8) (fun x => observed q k joint (c.idx x)) = _
  simp only [point,avg_sum]

theorem law_of_pair (tf : TriangleFree G) (hw : Normalized w) (q : ℕ) (hk : k < 40) :
    ∑ i ∈ Finset.range book8.size, (plain tf).P w i * observed q k true i =
    density G w * ∑ i ∈ Finset.range book8.size, (plain tf).P w i * observed q k false i := by
  rw [to_graph tf w q hk true,to_graph tf w q hk false]
  simp only [conditional_pair G hw,Finset.mul_sum]

end
end L128.Bound23.Lanes.Accord
#print axioms L128.Bound23.Lanes.Accord.twoEdge_mean
#print axioms L128.Bound23.Lanes.Accord.conditional_pair
#print axioms L128.Bound23.Lanes.Accord.law_of_pair

