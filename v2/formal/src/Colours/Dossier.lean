import Colours.Gram
import Colours.Scalars
import Colours.Axis
import Colours.Bands

/-! All physical expectations are combined before maximizing any of the real thresholds. -/
namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

open L128.Flags
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

variable {θ : V → ℝ}

open L128.Balance.Gram (MatrixBlock Booklet catalogue catalogue_valid)

structure Dossier where
  size : Table
  pairs : Table
  deg : Table
  guard : Table
  axis : Table
  plate : ℕ → Panel
  width : ℕ → Band
  slice : ℕ → ℕ → Panel
  breadth : ℕ → ℕ → Band
  turn : ℕ → Choice × Choice
  erase : ℕ → Choice
  joint : ℕ → Choice
  vote : ℕ → Choice
  g0 : Booklet
  g2 : Booklet
  g4 : Booklet
  s1 : Booklet
  t1 : Booklet
  s3 : Booklet
  t3 : Booklet
  n0 : Booklet
  n1 : Booklet
  n2 : Booklet
  n3 : Booklet

structure Dossier.Valid (S : Dossier) : Prop where
  g0 : S.g0.Valid
  g2 : S.g2.Valid
  g4 : S.g4.Valid
  s1 : S.s1.Valid
  t1 : S.t1.Valid
  s3 : S.s3.Valid
  t3 : S.t3.Valid
  n0 : S.n0.Valid
  n1 : S.n1.Valid
  n2 : S.n2.Valid
  n3 : S.n3.Valid

def Dossier.fee (S : Dossier) (v : View) : Due :=
  tangentFee S.size v+
  pairFee S.pairs v+
  large S.deg v+
  thin S.guard v+
  axisFee S.axis v+
  sideG S.plate v+
  sizeG S.width v+
  sideV S.slice v+
  sizeV S.breadth v+
  selectToward S.turn v+
  selectE S.erase v+
  selectJ S.joint v+
  selectV S.vote v+
  plain (mark03 S.g0 v)+
  plain (mark22 S.g2 v)+
  plain (mark41 S.g4 v)+
  ⟨mark12 S.s1 v,mark12 S.t1 v⟩+
  ⟨mark31 S.s3 v,mark31 S.t3 v⟩+
  reserve S.n0 0 v+
  reserve S.n1 1 v+
  reserve S.n2 2 v+
  reserve S.n3 3 v

theorem Dossier.positive {S : Dossier} (valid : S.Valid)
    (h : Setting G w A χ θ p B) : Earns w p χ θ B S.fee :=
  tangent_earns h S.size
    |>.add (pair_earns h S.pairs)
    |>.add (large_earns h S.deg)
    |>.add (thin_earns h S.guard)
    |>.add (axis_earns h S.axis)
    |>.add (sideG_earns h S.plate)
    |>.add (sizeG_earns h S.width)
    |>.add (sideV_earns h S.slice)
    |>.add (sizeV_earns h S.breadth)
    |>.add (selectToward_earns h S.turn)
    |>.add (selectE_earns h S.erase)
    |>.add (selectJ_earns h S.joint)
    |>.add (selectV_earns h S.vote)
    |>.add (gram03 h valid.g0)
    |>.add (gram22 h valid.g2)
    |>.add (gram41 h valid.g4)
    |>.add (gram12 h valid.s1 valid.t1)
    |>.add (gram31 h valid.s3 valid.t3)
    |>.add (reserve_earns h valid.n0 0)
    |>.add (reserve_earns h valid.n1 1)
    |>.add (reserve_earns h valid.n2 2)
    |>.add (reserve_earns h valid.n3 3)

end
end L128.Colours
#print axioms L128.Colours.Dossier.positive
