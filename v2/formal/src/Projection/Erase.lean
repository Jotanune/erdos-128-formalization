import Projection.Marginal
import Operator.PairMean

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


variable {r s : ℕ} {a : Matrix} {D : ℕ→ℕ} {ds : List ℕ}

theorem erased (h : design r 1 s ds=true)
    {x : Fin (r+(1+s))→V} (hx : Fits G x a) (A : ℕ→ℝ)
    (H : (Fin (1+s)→V)→ℝ) (B : Bool→ℝ)
    (hH : ∀ (d : ℕ) (σ : Sym (r+(1+s))), (∀ i,(σ i).val = pos d i.val) →
        H (last r (fun i=>x (σ i)))=B (a (pos d r) (pos d (r+1))))
    (hs : s ≤ 1) :
    (r.factorial*(1*s.factorial):ℝ)*charges A B (erase r D ds a) =
      sym (carrier r D G A H) x := by
  unfold charges erase
  rw [List.map_map,←List.sum_map_mul_left]
  apply grouped_sum h
  intro d _ σ hσ
  have he (z : Three r 1 s) :
      carrier r D G A H (fun i=>x (σ (blocks z i))) =
        A (asType r D a d)*B (a (pos d r) (pos d (r+1))) := by
    have hu : last r (fun i=>x (σ (blocks z i))) = last r (fun i=>x (σ i)) := by
      funext i
      simp only [last,blocks,join_right]
      have hjoin : joinPerm z.2.1 z.2.2 i = i := by
        refine Fin.addCases ?_ ?_ i
        · intro j
          rw [join_left,Subsingleton.elim (z.2.1 j) j]
        · intro j
          rw [join_right,show z.2.2 j=j from Fin.ext (by omega)]
      rw [hjoin]
    unfold carrier
    rw [hu,hH d σ hσ]
    congr 3
    apply invariant z.1
    intro i j
    apply Bool.eq_iff_iff.mpr
    rw [adjacency_fits]
    simp only [first,blocks,join_left]
    rw [←hx,hσ,hσ]
    rfl
  simp only [grouped,he,Finset.sum_const,Finset.card_univ,Three,Sym,Fintype.card_prod,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,Function.comp_apply,Nat.cast_mul]
  simp

variable [Fintype V] {b : Family} (tf : TriangleFree G) (hw : Normalized w)

include hw in
theorem erase_one (c : Complete.{u} (r+(1+0)) b) (A : ℕ→ℝ) (h : design r 1 0 ds=true) :
    expect tf w c (fun i=>charges A (fun _=>1) (erase r D ds (graph b i))) =
      (r+1:ℝ)*marginal r D G w A := by
  have ht := sym_expect tf c w _ (carrier r D G A (fun _ : Fin (1+0)→V=>1))
    (fun _ _ _ hx=>erased h hx A _ (fun _=>1) (fun _ _ _=>rfl) (by decide))
  rw [expect_mul] at ht
  unfold carrier at ht
  simp only [one_mul,mul_one,Nat.factorial_zero, Nat.cast_one] at ht
  rw [Flags.project hw (fun x : Fin r → V=>A (D (score r (adjacency G x)))) (1+0)] at ht
  apply mul_left_cancel₀ (a:=(r.factorial:ℝ)) (by positivity)
  rw [ht,Nat.factorial_succ]
  unfold marginal
  push_cast
  ring

include hw in
theorem erase_two (c : Complete.{u} (r+(1+1)) b) (A : ℕ→ℝ) (B : Bool→ℝ)
    (h : design r 1 1 ds=true) :
    expect tf w c (fun i=>charges A B (erase r D ds (graph b i))) =
      ((r+2:ℝ)*(r+1))*marginal r D G w A*
        lawMean (Flags.productLaw w w) (fun z=>B (decide (G.Adj z.1 z.2))) := by
  let H := fun x : Fin 2 → V=>B (decide (G.Adj (x 0) (x 1)))
  have ht := sym_expect tf c w _ (carrier r D G A H)
    (fun _ _ x hx=>erased h hx A H B (by
      intro d σ hσ
      simp only [H,last]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,←hx,hσ,hσ]
      rfl) (by decide))
  rw [expect_mul] at ht
  unfold carrier at ht
  simp only [Nat.factorial_one,Nat.cast_one,one_mul,mul_one] at ht
  rw [disjoint (a:=r) (b:=1+1) w (fun x=>A (D (score r (adjacency G x)))) H] at ht
  have hM : lawMean (iid w 2) H =
      lawMean (Flags.productLaw w w) (fun z=>B (decide (G.Adj z.1 z.2))) :=
    sample_two hw (fun z=>B (decide (G.Adj z.1 z.2)))
  apply mul_left_cancel₀ (a:=(r.factorial:ℝ)) (by positivity)
  rw [ht,hM]
  unfold marginal
  rw [Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  ring

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.erased
#print axioms L128.Bound23.Price.Projection.erase_one
#print axioms L128.Bound23.Price.Projection.erase_two
