import Main_ColoredPrimarySelectors
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

def lookupFlag (b:BaseAtlas) (kind:Fin 9) (word:Nat):Option Nat:=
  b.rows[kind.val]?.bind (fun xs=>key xs word)
noncomputable def flagGate (b:BaseAtlas) (r:Fin 28) (tag:Nat) (a:ColourSix):ℝ:=
  if b.selectedFlag a r=some tag then 1 else 0
noncomputable def smallGate {n:Nat} (b:BaseAtlas) (kind:Fin 9) (tag:Nat) (a:ColourData n):ℝ:=
  if lookupFlag b kind (flagCode a)=some tag then 1 else 0

def firstFour (r:Fin 28):Prop:=(baseFlags r).val=0 ∨ (3≤(baseFlags r).val ∧ (baseFlags r).val≤7)
def firstFive (r:Fin 28):Prop:=(baseFlags r).val=1 ∨ (baseFlags r).val=2

theorem digits4 (b:BaseAtlas) (r:Fin 28) (valid:firstFour r) (tag:Nat) (a:ColourSix):
    flagGate b r tag a=smallGate b (baseFlags r) tag (inducedColours a first4):=by
  let k:=baseFlags r
  have yes:k.val=0 ∨ (3≤k.val ∧ k.val≤7):=valid
  change (if (b.rows[k.val]?.bind fun xs=>key xs
    ((![(cutDown a first4),(cutDown a first5),(cutDown a first5),(cutDown a first4),(cutDown a first4),
         (cutDown a first4),(cutDown a first4),(cutDown a first4),(cutDown a shift2)]:Fin 9→Nat) k))=some tag then (1:ℝ) else 0)=
    (if (b.rows[k.val]?.bind fun xs=>key xs (cutDown a first4))=some tag then 1 else 0)
  clear_value k
  fin_cases k <;> first |rfl | norm_num at yes

theorem digits5 (b:BaseAtlas) (r:Fin 28) (valid:firstFive r) (tag:Nat) (a:ColourSix):
    flagGate b r tag a=smallGate b (baseFlags r) tag (inducedColours a first5):=by
  let k:=baseFlags r
  have yes:k.val=1 ∨ k.val=2:=valid
  change (if (b.rows[k.val]?.bind fun xs=>key xs
    ((![(cutDown a first4),(cutDown a first5),(cutDown a first5),(cutDown a first4),(cutDown a first4),
         (cutDown a first4),(cutDown a first4),(cutDown a first4),(cutDown a shift2)]:Fin 9→Nat) k))=some tag then (1:ℝ) else 0)=
    (if (b.rows[k.val]?.bind fun xs=>key xs (cutDown a first5))=some tag then 1 else 0)
  clear_value k
  fin_cases k <;> first |rfl | norm_num at yes

theorem digits2 (b:BaseAtlas) (r:Fin 28) (valid:(baseFlags r).val=8) (tag:Nat) (a:ColourSix):
    flagGate b r tag a=smallGate b (baseFlags r) tag (inducedColours a shift2):=by
  have eq:baseFlags r=8:=Fin.ext valid
  simp only [flagGate,BaseAtlas.selectedFlag,eq,smallGate,lookupFlag]
  rfl

theorem gate_nonnegative {n:Nat} (b:BaseAtlas) (kind:Fin 9) (tag:Nat) (a:ColourData n):
    0≤smallGate b kind tag a:=by unfold smallGate;split <;> norm_num

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.digits4
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.digits5
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.digits2
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.gate_nonnegative
