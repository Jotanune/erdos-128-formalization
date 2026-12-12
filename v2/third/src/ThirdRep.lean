import ThirdWalk
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction
variable {E : Rel₁₂} {p n m d : ℕ}


/-- Lower triangle lookup, on both orientations. -/
def owned (q i j : ℕ) := (row q (max i j)).testBit (min i j)

theorem final_bits (sy : Symmetric E) (ir : Irreflexive E) (h : Prefix E p 12)
    (i j : V₁₂) : owned p i.val j.val = true ↔ E i j := by
  unfold owned
  rcases lt_trichotomy i j with ij|eq|ji
  · rw [max_eq_right (show i.val≤j.val from ij.le),min_eq_left (show i.val≤j.val from ij.le),h i j]
    simp only [i.isLt,ij,true_and]
  · subst j
    rw [max_self,min_self,h i i]
    simp [ir i]
  · rw [max_eq_left (show j.val≤ i.val from ji.le),min_eq_right (show j.val≤ i.val from ji.le),h j i]
    simp only [j.isLt,ji,true_and]
    exact ⟨fun e=>sy e,fun e=>sy e⟩

def digit (t i : ℕ) := (t >>> (4*i)) % 16
def maps (r q t : ℕ) :=
  (List.range 12).all fun i=>
    decide (digit t i<12) &&
    (List.range 12).all fun j=>
      (i == j || digit t i != digit t j) &&
      (Palette.edge r i j == owned q (digit t i) (digit t j))

theorem represented (sy : Symmetric E) (ir : Irreflexive E)
    {r q t : ℕ} {k : V₁₂} (h : Prefix E q 12)
    (rep : Palette.validRow r (censusRows k)) (valid : maps r q t = true) :
    ∃ π : Equiv.Perm V₁₂,∀ i j,j∈censusRows k i ↔ E (π i) (π j) := by
  have good (i : V₁₂) := List.all_eq_true.mp valid i.val (List.mem_range.mpr i.isLt)
  have size (i : V₁₂) : digit t i<12 := by
    have test:=good i
    rw [Bool.and_eq_true,decide_eq_true_eq] at test
    exact test.1
  let f (i : V₁₂) : V₁₂:=⟨digit t i,size i⟩
  have pair (i j : V₁₂) : (i=j ∨ f i ≠ f j) ∧
      Palette.edge r i j = owned q (f i) (f j) := by
    have test:=good i
    rw [Bool.and_eq_true] at test
    have e := List.all_eq_true.mp test.2 j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at e
    exact ⟨e.1.imp (fun same=>Fin.ext same) (fun off eq=>off (congrArg Fin.val eq)),e.2⟩
  have inj : Function.Injective f := fun i j eq=>(pair i j).1.resolve_right (not_not.mpr eq)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),?_⟩
  intro i j
  change _ ↔ E (f i) (f j)
  rw [←rep i j,(pair i j).2,final_bits sy ir h]

def limited (accept : ℕ→Bool) (stop : ℕ) : ℕ→ℕ→Bool
  | 0,p=>accept p
  | d+1,p=>if stop=d+1 then accept p else
    let n:=11-d
    (List.range (2^d)).all fun x=> !legal p n d x || limited accept stop d (append p n x)

theorem glue {a b : ℕ→Bool} {stop : ℕ} (le : stop≤d)
    (top : limited a stop d p=true)
    (parts : ∀ q,a q = true → walk b stop q=true) : walk b d p=true := by
  induction d generalizing p with
  | zero =>
    have e : stop=0:=by omega
    subst stop
    exact parts p top
  | succ d ih =>
    rw [limited] at top
    split at top
    · rename_i eq
      subst stop
      exact parts p top
    rw [walk]
    apply List.all_eq_true.mpr
    intro x hx
    have ok := List.all_eq_true.mp top x hx
    rw [Bool.or_eq_true] at ok ⊢
    exact ok.imp_right (fun rest=>ih (by omega) rest)

end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.final_bits
#print axioms SparseHalfSuite.Graphon.Third.Census.represented
#print axioms SparseHalfSuite.Graphon.Third.Census.glue
