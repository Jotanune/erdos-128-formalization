import HalfEnergy
import R3_Window

namespace SparseHalfSuite.CriticalControls
open SpectralReplay R3Window R3Spectral
open BigOperators
abbrev vertex (g : Graph) := Fin g.units.size
abbrev RV (g : Graph) := vertex g → ℚ
def atQ (a : Array ℚ) (i : Nat) := a[i]?.getD 0
def weight (g : Graph) : RV g := fun i => (g.units[i.val]?.getD 0 : ℚ)/g.units.toList.sum
def adjacencyQ (g : Graph) (i j : vertex g) : ℚ := if g.adj i.val j.val then 1 else 0
def adjacency (g : Graph) : M (vertex g) := fun i j => (adjacencyQ g i j : ℝ)
def caps (g : Graph) : V (vertex g) := fun i => (weight g i : ℝ)
def rationalForm (g : Graph) (f h : RV g) : ℚ := ∑ i, f i*(∑ j, adjacencyQ g i j*h j)
def bill (g : Graph) (f : RV g) : ℚ := rationalForm g f f/2
def mass {g : Graph} (f : RV g) : ℚ := ∑ i, f i
def actual (g : Graph) (f : Array ℚ) : RV g := fun i => atQ f i.val

structure Record where
  entry : Graph × Cert
  budget : ℚ
  allocation : Array ℚ
  residual : Array ℚ
  complement : Bool

def clip (g : Graph) (u : Array Int) : RV g := fun i => (u[i.val]?.getD 0 : ℚ)/100000000
def modeMean (g : Graph) (u : Array Int) := mass (g:=g) fun i => weight g i * clip g u i

def scaleCheck (g : Graph) (u : Array Int) (f : RV g) (bound : ℚ) (comp : Bool) : Bool :=
  let v := clip g u
  let w := weight g
  let mu := modeMean g u
  let m := |mu|
  let sign : ℚ := if 0≤mu then 1 else -1
  let raw := fun i => w i*(1+sign*v i)/(2*(1+m))
  let p := bill g w
  let z := bill g (fun i => w i*v i)
  decide (u.size=g.units.size ∧ (∀ i, -1≤v i ∧ v i≤1) ∧
    bound=(2*(p+z)+4*p*m)/(8*(1+m)^2) ∧ ∀ i, f i=if comp then w i-raw i else raw i)

def shoreCheck (g : Graph) (mask side : Nat) (half comp : Bool) (res : Array ℚ) (f : RV g) (bound : ℚ) : Bool :=
  let w := weight g
  let s := mass (g:=g) fun i => if mask.testBit i.val then w i else 0
  let bvec : RV g := fun i => if side.testBit i.val then w i else 0
  let c : RV g := fun i => if mask.testBit i.val then 0 else w i
  let b := mass bvec
  let k := s/(2*b)
  let r := actual g res
  let rc := fun i => c i-r i
  let t := (49/2000)*(1-s)^2
  let cross := rationalForm g bvec c
  decide (0<b ∧ s≤2*b ∧ ∀ i : vertex g, side.testBit i.val=true → mask.testBit i.val=true) &&
    decide ((∀ i, 0≤r i ∧ r i≤c i) ∧ 2*mass r=1-s ∧ bill g r≤t ∧
      (half=true → (∀ i j : vertex g, mask.testBit i.val=false → mask.testBit j.val=false →
        (∑ h, adjacencyQ g i h*c h)=(∑ h, adjacencyQ g j h*c h)) ∧ bill g rc=bill g r) ∧
      bound=t+k^2*bill g bvec+k*cross/(if half then 2 else 1) ∧
      (comp=true → half=true) ∧ ∀ i, f i=k*bvec i+(if comp then rc i else r i))

def modelCheck (r : Record) : Bool :=
  let g := r.entry.1
  let f := actual g r.allocation
  match r.entry.2 with
  | .mode u => scaleCheck g u f r.budget r.complement
  | .shore S B half => shoreCheck g S B half r.complement r.residual f r.budget

def Valid (g : Graph) (f : RV g) (q : ℚ) : Prop :=
  (∀ i, 0<weight g i) ∧ mass (weight g)=1 ∧ (∀ i, 0≤f i ∧ f i≤weight g i) ∧
  mass f=1/2 ∧ bill g f≤q
instance (g : Graph) (f : RV g) (q : ℚ) : Decidable (Valid g f q) := by unfold Valid; infer_instance

def validRecord (r : Record) : Bool :=
  let g := r.entry.1
  let rho := 2*bill g (weight g)
  g.valid && modelCheck r && decide (2486/10000≤rho ∧ rho≤3197/10000 ∧
    r.allocation.size=g.units.size ∧ r.budget<3/125 ∧ Valid g (actual g r.allocation) r.budget)

theorem real_bill (g : Graph) (f : RV g) :
    (bill g f : ℝ)=energy (adjacency g) (fun i => (f i:ℝ)) := by
  simp [bill,rationalForm,energy,R4Rounding.cost,R3Spectral.form,R3Spectral.row,adjacency]

theorem physical {g : Graph} {f : RV g} {q : ℚ} (h : Valid g f q) :
    (fun i => (f i:ℝ))∈halves (caps g) ∧ energy (adjacency g) (fun i => (f i:ℝ))≤q ∧
    beta (adjacency g) (caps g)≤q := by
  obtain ⟨positive,unit,room,half,bound⟩ := h
  have hw : capacities (caps g) := by
    constructor
    · intro i; unfold caps; exact_mod_cast (positive i).le
    · unfold caps; unfold mass at unit; exact_mod_cast unit
  have hf : (fun i => (f i:ℝ))∈halves (caps g) := by
    constructor
    · intro i
      change 0≤(f i:ℝ) ∧ (f i:ℝ)≤(weight g i:ℝ)
      constructor
      · exact_mod_cast (room i).1
      · exact_mod_cast (room i).2
    · change ∑ i,(f i:ℝ)=1/2
      unfold mass at half
      rw [←Rat.cast_sum,half]
      norm_num
  have price : energy (adjacency g) (fun i => (f i:ℝ))≤q := by
    rw [←real_bill]; exact_mod_cast bound
  exact ⟨hf,price,(beta_le hw hf).trans price⟩

theorem actual_witness {r : Record} (h : validRecord r=true) :
    ∃ f∈halves (caps r.entry.1), energy (adjacency r.entry.1) f≤(r.budget:ℝ) ∧
      beta (adjacency r.entry.1) (caps r.entry.1)≤(r.budget:ℝ) ∧ r.budget<3/125 := by
  simp only [validRecord, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_,_⟩,_,_,_,lt,proof⟩ := h
  obtain ⟨room,price,beta⟩ := physical proof
  exact ⟨_,room,price,beta,lt⟩

#print axioms SparseHalfSuite.CriticalControls.real_bill
#print axioms SparseHalfSuite.CriticalControls.physical
#print axioms SparseHalfSuite.CriticalControls.actual_witness
end SparseHalfSuite.CriticalControls
