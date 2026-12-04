import Main_PolicyTreeRead
import Main_PolicyMinimumLeaf
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def cheaperComplement (g : Graph) (x : ℕ→ℝ) :=
  min (SparseHalfSuite.energy (fullAdj g) (fun i=>x i.val)) (SparseHalfSuite.energy (fullAdj g) (fun i=>vertexWeight g i.val-x i.val))

/-- The expected physical leaf energy under the unique centred probabilities for the two hitting times. -/
inductive TreeWith (g : Graph) (dirs : Array Vec) (bits : Array ℕ) (rule : (s : State)→V (Fin s.active.size)→Prop) : ℕ → ℕ → State → (ℕ→ℝ) → ℝ → Prop where
  | leaf {idx s x} : FaceState g s x → s.active.size=1 → TreeWith g dirs bits rule idx 0 s x (cheaperComplement g x)
  | fork {idx fuel s l r x A B} (d : V (Fin s.active.size)) (τ σ : ℝ) :
    FaceState g s x → rule s d → VecTruth (dirs[R2Replay.mask s.active]!) d → (∑ i,d i)=0 → 0<τ → 0<σ →
    endpoint g s (dirs[R2Replay.mask s.active]!) (packedPair bits idx%16)=some l → endpoint g s ((dirs[R2Replay.mask s.active]!).map Box.neg) (packedPair bits idx/16)=some r →
    τ=rayTime s (dirs[R2Replay.mask s.active]!) (packedPair bits idx%16) x (vertexWeight g) (liftDirection s.active d) →
    σ=rayTime s ((dirs[R2Replay.mask s.active]!).map Box.neg) (packedPair bits idx/16) x (vertexWeight g) (fun i=>-(liftDirection s.active d) i) →
    TreeWith g dirs bits rule (2*idx+1) fuel l (fun i=>x i+τ*(liftDirection s.active d) i) A →
    TreeWith g dirs bits rule (2*idx+2) fuel r (fun i=>x i+σ*(-(liftDirection s.active d) i)) B →
    TreeWith g dirs bits rule idx (fuel+1) s x ((σ/(τ+σ))*A+(1-σ/(τ+σ))*B)

abbrev TreeMean (g : Graph) (dirs : Array Vec) (bits : Array ℕ) := TreeWith g dirs bits (fun _ _=>True)

def TangentBank (g : Graph) (dirs : Array Vec) (bits : Array ℕ) : Prop :=
  ∀ (s : State) (x : ℕ→ℝ) (idx fuel : ℕ) (bill : ℤ),FaceState g s x →
    R2Replay.tree g dirs bits s idx (fuel+1)=some bill →
    ∃ d : V (Fin s.active.size),VecTruth dirs[R2Replay.mask s.active]! d ∧ (∑ i,d i)=0

theorem selected_tree_mean (g : Graph) (dirs : Array Vec) (bits : Array ℕ) (good : g.valid=true)
    (rule : (s : State)→V (Fin s.active.size)→Prop) (inv : State→Prop)
    (move : ∀ s t v i,inv s → endpoint g s v i=some t → inv t)
    (choose : ∀ s x idx fuel bill,inv s → FaceState g s x → R2Replay.tree g dirs bits s idx (fuel+1)=some bill →
      ∃ d : V (Fin s.active.size),VecTruth dirs[R2Replay.mask s.active]! d ∧ (∑ i,d i)=0 ∧ rule s d) (idx fuel : ℕ) (s : State) (x : ℕ→ℝ) (truth : FaceState g s x)
    (valid : inv s) (bill : ℤ) (ok : R2Replay.tree g dirs bits s idx fuel=some bill) :
    ∃ M : ℝ,TreeWith g dirs bits rule idx fuel s x M ∧ (bill:ℝ)/(R2Replay.scale:ℝ)≤M := by
  induction fuel generalizing idx s x bill with
  | zero=>
    obtain ⟨e,leaf,code⟩:=leaf_decoder g dirs bits s idx bill ok
    refine ⟨cheaperComplement g x,.leaf truth (min_leaf_data g s e leaf).1,?_⟩
    change _≤cheaperComplement g x
    unfold cheaperComplement;rw [←two_leaf_costs g s x truth e good leaf]
    let n:ℤ:=g.units.toList.sum
    have mass:=(valid_full_graph g good).1
    have pos : 0<4*n^2 := by dsimp [n];positivity
    have floor:=Int.ediv_mul_le ((e:ℤ)*R2Replay.scale) pos.ne'
    have bound : (bill:ℝ)*(4*(g.units.toList.sum:ℝ)^2)≤(e:ℝ)*(R2Replay.scale:ℝ) := by
      have casted := (Int.cast_le (R:=ℝ)).mpr floor
      simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast] at casted
      rw [code];exact casted
    apply (div_le_div_iff₀ (by norm_num [R2Replay.scale]) (by positivity)).mpr bound
  | succ fuel ih=>
    obtain ⟨l,r,a,b,left,right,subA,subB,code⟩:=fork_decoder g dirs bits s idx fuel bill ok
    obtain ⟨d,enc,zero,choice⟩:=choose s x idx fuel bill valid truth ok
    let v:=dirs[R2Replay.mask s.active]!
    let k:=packedPair bits idx
    let h:=liftDirection s.active d
    let τ:=rayTime s v (k%16) x (vertexWeight g) h
    let σ:=rayTime s (v.map Box.neg) (k/16) x (vertexWeight g) (fun i=>-h i)
    have mass:=(valid_full_graph g good).1
    obtain ⟨pt,ps,hl,hr⟩:=two_physical_endpoints g s x truth mass v d enc zero _ _ l r left right
    obtain ⟨A,ltree,lb⟩:=ih _ _ _ hl (move _ _ _ _ valid left) a subA
    obtain ⟨B,rtree,rb⟩:=ih _ _ _ hr (move _ _ _ _ valid right) b subB
    have prob:=(physical_fork_odds g s l r x truth mass v d enc _ _ left right).1
    obtain ⟨rangeP,_⟩:=centred_chances τ σ pt ps
    refine ⟨_,.fork d τ σ truth choice enc zero pt ps left right rfl rfl ltree rtree,?_⟩
    rw [code]
    exact expectation_bill _ a b _ A B prob ⟨rangeP.1.le,rangeP.2.le⟩ lb rb

theorem physical_tree_mean (g : Graph) (dirs : Array Vec) (bits : Array ℕ) (good : g.valid=true)
    (bank : TangentBank g dirs bits) (idx fuel : ℕ) (s : State) (x : ℕ→ℝ) (truth : FaceState g s x)
    (bill : ℤ) (ok : R2Replay.tree g dirs bits s idx fuel=some bill) :
    ∃ M : ℝ,TreeMean g dirs bits idx fuel s x M ∧ (bill:ℝ)/(R2Replay.scale:ℝ)≤M := by
  apply selected_tree_mean g dirs bits good (fun _ _=>True) (fun _=>True) (fun _ _ _ _ _ _=>trivial) _ idx fuel s x truth trivial bill ok
  intro t y j n b _ actual pass
  obtain ⟨d,enc,zero⟩:=bank t y j n b actual pass
  exact ⟨d,enc,zero,trivial⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.selected_tree_mean
#print axioms SparseHalfSuite.ReplayBounds.physical_tree_mean
