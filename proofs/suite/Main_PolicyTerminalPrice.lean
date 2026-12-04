import Main_PolicyPriceLedger
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def highUnits (g : Graph) (s : State) := (List.range g.units.size).map (fun i=>if s.high[i]! then 2*g.units[i]! else 0)
def finalUnits (g : Graph) (s : State) :=
  let v:=highUnits g s
  v.toArray.set! s.active[0]! (g.units.toList.sum-v.sum)
def rawRow (g : Graph) (v : Array ℕ) (i : ℕ) (js : List ℕ) (a : ℕ) : ℕ := Id.run do
  let mut val:=a
  for j in js do
    if g.adj i j then val:=val+v[i]!*v[j]!
  return val
def rawRows (g : Graph) (v : Array ℕ) (is : List ℕ) (a : ℕ) : ℕ := Id.run do
  let mut val:=a
  for i in is do
    for j in upperSites g.units.size i do
      if g.adj i j then val:=val+v[i]!*v[j]!
  return val

theorem terminal_receipt (g : Graph) (s : State) (num den : ℕ) (ok : terminal g s num den=true) :
    s.active.size=1 ∧ (highUnits g s).sum≤g.units.toList.sum ∧
    g.units.toList.sum-(highUnits g s).sum≤2*g.units[s.active[0]!]! ∧
    0<den ∧ den<50*num ∧ rawRows g (finalUnits g s) (List.range g.units.size) 0*den=
      4*g.units.toList.sum*g.units.toList.sum*num := by
  let n:=g.units.toList.sum
  let v:=highUnits g s
  change (if s.active.size != 1 then false else if v.sum>n || n-v.sum>2*g.units[s.active[0]!]! then false else
    (den>0 && 50*num>den && rawRows g (finalUnits g s) (List.range g.units.size) 0*den==4*n*n*num))=true at ok
  split_ifs at ok with h reject
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have size : s.active.size=1 := by simpa using h
  have caps : v.sum≤n ∧ n-v.sum≤2*g.units[s.active[0]!]! := by simpa using reject
  exact ⟨size,caps.1,caps.2,ok.1.1,ok.1.2,ok.2⟩

theorem raw_energy_scaled (g : Graph) (v : Array ℕ) (c : ℝ) :
    (rawRows g v (List.range g.units.size) 0:ℝ)*c^2=
      upperPrice g (fun i=>(v[i]!:ℝ)*c) := by
  let x (i : ℕ):=(v[i]!:ℝ)*c
  have row (i : ℕ) (js : List ℕ) (a : ℕ) :
      (rawRow g v i js a:ℝ)*c^2=(a:ℝ)*c^2+(js.map (edgePrice g x i)).sum := by
    induction js generalizing a with
    | nil=>simp [rawRow]
    | cons j js ih=>
      cases e : g.adj i j with
      | false=>simpa [rawRow,edgePrice,e] using ih a
      | true=>
        have h:=ih (a+v[i]!*v[j]!)
        simp only [Nat.cast_add,Nat.cast_mul] at h
        simp [rawRow,edgePrice,e,x] at h ⊢
        linarith only [h,show ((a:ℝ)+(v[i]!:ℝ)*v[j]!)*c^2=(a:ℝ)*c^2+((v[i]!:ℝ)*c)*((v[j]!:ℝ)*c) by ring]
  have work (sites : List ℕ) (a : ℕ) : (rawRows g v sites a:ℝ)*c^2=(a:ℝ)*c^2+
      (sites.map (fun i=>((upperSites g.units.size i).map (edgePrice g x i)).sum)).sum := by
    induction sites generalizing a with
    | nil=>simp [rawRows]
    | cons i sites ih=>
      have h:=ih (rawRow g v i (upperSites g.units.size i) a)
      rw [row] at h
      simpa [rawRows,rawRow,add_assoc] using h
  simpa only [Nat.cast_zero,zero_mul,zero_add,x,upperPrice] using work (List.range g.units.size) 0

def terminalVector (g : Graph) (s : State) (i : ℕ) : ℝ :=
  ((finalUnits g s)[i]!:ℝ)*(2*(g.units.toList.sum:ℝ))⁻¹

theorem normalized_terminal_price {b n d v : ℝ} (n0 : n≠0) (d0 : d≠0) (eq : b*d=4*n*n*v) :
    b*(2*n)⁻¹^2=v/d := by
  field_simp [n0,d0];linarith only [eq]

theorem terminal_exact (g : Graph) (s : State) (num den : ℕ) (positive : g.units.toList.sum≠0)
    (ok : terminal g s num den=true) :
    upperPrice g (terminalVector g s)=(num:ℝ)/den ∧ 1/50<(num:ℝ)/den := by
  obtain ⟨_,_,_,dp,cross,cost⟩:=terminal_receipt g s num den ok
  have denpos : 0<(den:ℝ) := by exact_mod_cast dp
  have npos : (g.units.toList.sum:ℝ)≠0 := by exact_mod_cast positive
  have value : (rawRows g (finalUnits g s) (List.range g.units.size) 0:ℝ)*den=
      4*(g.units.toList.sum:ℝ)*g.units.toList.sum*num := by exact_mod_cast cost
  constructor
  · unfold terminalVector
    rw [←raw_energy_scaled g (finalUnits g s) (2*(g.units.toList.sum:ℝ))⁻¹]
    exact normalized_terminal_price npos denpos.ne' value
  · apply (lt_div_iff₀ denpos).mpr
    have h : (den:ℝ)<50*num := by exact_mod_cast cross
    linarith
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.terminal_receipt
#print axioms SparseHalfSuite.ReplayBounds.raw_energy_scaled
#print axioms SparseHalfSuite.ReplayBounds.normalized_terminal_price
#print axioms SparseHalfSuite.ReplayBounds.terminal_exact

