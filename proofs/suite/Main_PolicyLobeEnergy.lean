import Main_PolicyLobeMode
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def regionalMass {n : ℕ} (a e : V (Fin n)) (k : ℕ) : ℝ :=
  ∑ i : Fin n,if i.val<k then (e i)^2/a i else 0

def massInterval (w h : Vec) (n k : ℕ) : Box := sumV (makeV n fun i=>
  if i<k then ((SpectralReplay.get h i).mul (SpectralReplay.get h i)).div (SpectralReplay.get w i) else z)

theorem mass_interval_read {n : ℕ} (w h : Vec) (a e : V (Fin n)) (k : ℕ)
    (weights : VecTruth w a) (mode : VecTruth h e) (guards : ∀ i : Fin n,(SpectralReplay.get w i.val).avoidZero=true) :
    Encloses (massInterval w h n k) (regionalMass a e k) := by
  apply vec_sum
  constructor
  · simp [makeV]
  · intro i
    rw [make_coord _ _ _ i.isLt]
    by_cases inside : i.val<k
    · simp only [inside,if_true,pow_two];exact quotient (product (mode.2 i) (mode.2 i)) (weights.2 i) (guards i)
    · simpa only [inside,if_false,z,Int.cast_zero] using whole 0

def concentratedBill (g : Graph) (U : Array ℕ) (p : Proposal) (k : ℕ) : Bool :=
  match lobeBoxes g U p with
  | none=>false
  | some h=>
    let w:=localWeights g U
    (w.all Box.avoidZero) && decide (1000000*(massInterval w h U.size k).hi<(massInterval w h U.size U.size).lo)

theorem concentrated_mode (g : Graph) (U : Array ℕ) (p : Proposal) (k : ℕ) (good : g.valid=true)
    (indices : ∀ i : Fin U.size,U[i.val]!<g.units.size) (bill : concentratedBill g U p k=true) :
    let a:=realWeights g U
    let H:=activeReal g U
    let K:=fullStiffness H a (image H a)
    ∃ (e : V (Fin U.size)) (lam : ℝ),form (fullMass a) e e=1 ∧ PSD (pencil K (fullMass a) lam) ∧
      (∀ i,row K e i=lam*row (fullMass a) e i) ∧ 1000000*regionalMass a e k<regionalMass a e U.size := by
  let a:=realWeights g U
  let w:=localWeights g U
  unfold concentratedBill at bill
  cases run : lobeBoxes g U p with
  | none=>simp [run] at bill
  | some h=>
    rw [run] at bill
    simp only [Bool.and_eq_true,decide_eq_true_eq] at bill
    obtain ⟨e,lam,b,norm,minimal,eig,_,enc⟩:=lobe_mode g U p h good indices run
    have mass:=(valid_active_law g U good indices).1
    have weights : VecTruth w a:=weights_truth g U indices mass
    have guards (i : Fin U.size) : (SpectralReplay.get w i.val).avoidZero=true := by
      have hi : i.val<w.size:=weights.1.symm ▸ i.isLt
      simpa only [SpectralReplay.get,getElem?_pos w i.val hi,Option.getD_some] using (Array.all_eq_true.mp bill.1) i.val hi
    have core:=mass_interval_read w h a _ k weights enc guards
    have total:=mass_interval_read w h a _ U.size weights enc guards
    have sep : 1000000*((massInterval w h U.size k).hi:ℝ)<(massInterval w h U.size U.size).lo := by exact_mod_cast bill.2
    have strict : (1000000*regionalMass a (fun i=>b*e i) k)*scale<regionalMass a (fun i=>b*e i) U.size*scale := by
      linarith only [core.2,total.1,sep]
    have scaled (m : ℕ) : regionalMass a (fun i=>b*e i) m=b^2*regionalMass a e m := by
      simp [regionalMass,mul_pow,mul_div_assoc,mul_ite,Finset.mul_sum]
    have cmp:=lt_of_mul_lt_mul_right strict scale_pos.le
    rw [scaled,scaled] at cmp
    refine ⟨e,lam,norm,minimal,eig,?_⟩
    by_contra! no
    nlinarith only [cmp,mul_nonneg (sq_nonneg b) (sub_nonneg.mpr no)]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.mass_interval_read
#print axioms SparseHalfSuite.ReplayBounds.concentrated_mode
