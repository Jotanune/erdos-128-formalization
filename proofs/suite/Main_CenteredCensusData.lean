import Main_CensusPrice
open Finset SpectralReplay
namespace SparseHalfSuite.CenteredCensus

structure Witness where
  graph : Graph
  pivot : Nat
  denominator : Int
  gramScale : Int
  controller : Array (Array Int)
  factors : Array (Array Int)

abbrev Sites (c : Witness) := Fin c.graph.units.size

def integerWeight (c : Witness) (i : Sites c) : ℤ := c.graph.units[i.val]!
def integerGram (c : Witness) (i j : Sites c) : ℤ := (c.controller[i.val]!)[j.val]!
def factor (c : Witness) (i k : Sites c) : ℤ := (c.factors[i.val]!)[k.val]!
def factorGram (c : Witness) (i j : Sites c) : ℤ := ∑ k : Sites c,factor c i k*factor c j k

def residual (c : Witness) (i j : Sites c) : ℤ :=
  if i.val=c.pivot ∨ j.val=c.pivot then 0
  else c.gramScale*integerGram c i j-c.denominator*factorGram c i j

def degreeUnits (c : Witness) (i : Sites c) : ℤ :=
  ∑ j : Sites c,if c.graph.adj i j then integerWeight c j else 0

def doubledPay (c : Witness) : ℤ :=
  ∑ i : Sites c,∑ j : Sites c,if c.graph.adj i j then
    integerWeight c i*integerWeight c j*(c.denominator+integerGram c i j) else 0

def IntegerChecks (c : Witness) : Prop :=
  c.graph.valid=true ∧ c.pivot<c.graph.units.size ∧ 0<c.denominator ∧ 0<c.gramScale ∧
  (∀ i j : Sites c, integerGram c i j=integerGram c j i) ∧
  (∀ i : Sites c,integerGram c i i=c.denominator) ∧
  (∀ i : Sites c,(∑ j,integerGram c i j*integerWeight c j)=0) ∧
  (∀ i : Sites c,(∑ j : Sites c,if i=j then 0 else |residual c i j|)≤residual c i i) ∧
  (∀ i : Sites c,2*(c.graph.units.toList.sum:ℤ)≤25*degreeUnits c i ∧
      2500*degreeUnits c i≤919*(c.graph.units.toList.sum:ℤ)) ∧
  100*doubledPay c<14*c.denominator*(c.graph.units.toList.sum:ℤ)^2

instance (c : Witness) : Decidable (IntegerChecks c) := by unfold IntegerChecks;infer_instance

/-- Each row stores successive zigzag-signed entries in fixed-width binary slots. -/
def decode (bits n : Nat) (rows : Array Nat) : Array (Array Int) :=
  rows.map fun raw=>(Array.range n).map fun i=>
    let v := (raw >>> (bits*i)) % (2^bits)
    if v%2=0 then (v/2:Int) else -(((v+1)/2:Nat):Int)

theorem factorGram_sym (c : Witness) (i j : Sites c) : factorGram c i j=factorGram c j i := by
  apply sum_congr rfl;intro k _;rw [mul_comm]

theorem residual_sym (c : Witness) (sy : ∀ i j,integerGram c i j=integerGram c j i) (i j : Sites c) :
    residual c i j=residual c j i := by simp only [residual,sy i j,factorGram_sym c i j,or_comm]

end SparseHalfSuite.CenteredCensus
#print axioms SparseHalfSuite.CenteredCensus.factorGram_sym
#print axioms SparseHalfSuite.CenteredCensus.residual_sym
