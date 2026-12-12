import Projection.Settlement
import Projection.Rates

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

set_option Elab.async false
def raw_lab0 : Unlinked :=
  ⟨integerAt (signed 36028797018963968 (bundleData% "data/projection/line/lab0/a.bin" 7 410)),
   integerAt (signed 36028797018963968 (bundleData% "data/projection/line/lab0/b.bin" 7 107))⟩
def raw_lab1 : Unlinked :=
  ⟨integerAt (signed 36028797018963968 (bundleData% "data/projection/line/lab1/a.bin" 7 410)),
   integerAt (signed 36028797018963968 (bundleData% "data/projection/line/lab1/b.bin" 7 107))⟩
def raw_lab2 : Unlinked :=
  ⟨integerAt (signed 36028797018963968 (bundleData% "data/projection/line/lab2/a.bin" 7 410)),
   integerAt (signed 36028797018963968 (bundleData% "data/projection/line/lab2/b.bin" 7 107))⟩
def raw_flat0 : Unlinked :=
  ⟨integerAt (signed 9223372036854775808 (bundleData% "data/projection/line/flat0/a.bin" 8 410)),
   integerAt (signed 128 (bundleData% "data/projection/line/flat0/b.bin" 1 107))⟩
def raw_pin0 : Unlinked :=
  ⟨integerAt (signed 9223372036854775808 (bundleData% "data/projection/line/pin0/a.bin" 8 410)),
   integerAt (signed 9223372036854775808 (bundleData% "data/projection/line/pin0/b.bin" 8 107))⟩
def raw_pin1 : Unlinked :=
  ⟨integerAt (signed 9223372036854775808 (bundleData% "data/projection/line/pin1/a.bin" 8 410)),
   integerAt (signed 9223372036854775808 (bundleData% "data/projection/line/pin1/b.bin" 8 107))⟩
def raw_pin2 : Unlinked :=
  ⟨integerAt (signed 9223372036854775808 (bundleData% "data/projection/line/pin2/a.bin" 8 410)),
   integerAt (signed 9223372036854775808 (bundleData% "data/projection/line/pin2/b.bin" 8 107))⟩
def raw_hinge0 : Unlinked :=
  ⟨integerAt (signed 9223372036854775808 (bundleData% "data/projection/line/hinge0/a.bin" 8 410)),
   integerAt (signed 9223372036854775808 (bundleData% "data/projection/line/hinge0/b.bin" 8 107))⟩
def raw_hinge1 : Unlinked :=
  ⟨integerAt (signed 9223372036854775808 (bundleData% "data/projection/line/hinge1/a.bin" 8 410)),
   integerAt (signed 9223372036854775808 (bundleData% "data/projection/line/hinge1/b.bin" 8 107))⟩

def unlinkedBank : ℕ → Affine
  | 0=>raw_lab0.lower
  | 1=>raw_lab1.lower
  | 2=>raw_lab2.lower
  | 3=>raw_flat0.lower
  | 4=>raw_pin0.lower
  | 5=>raw_pin1.lower
  | 6=>raw_pin2.lower
  | 7=>raw_hinge0.lower
  | _=>raw_hinge1.lower

def voucher (s : Slab) (x : Lanes.Term) : Coupon :=
  if s.support.key="West" ∧ x.ident=3014 then ⟨⟨261700,295000⟩,1,50,[(0,⟨1,0,0⟩),(1,⟨0,1,0⟩),(2,⟨0,0,1⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3015 then ⟨⟨261700,295000⟩,1,200,[(0,⟨2,1,0⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3016 then ⟨⟨261700,295000⟩,1,100,[(0,⟨0,1,2⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3017 then ⟨⟨261700,295000⟩,1,100,[(1,⟨2,1,0⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3018 then ⟨⟨261700,295000⟩,1,50,[(1,⟨0,1,2⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3019 then ⟨⟨261700,295000⟩,1,200,[(2,⟨2,1,0⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3020 then ⟨⟨261700,295000⟩,1,100,[(2,⟨0,1,2⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3021 then ⟨⟨261700,295000⟩,1,50,[(0,⟨0,0,1⟩),(1,⟨0,1,0⟩),(2,⟨1,0,0⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3022 then ⟨⟨261700,295000⟩,1,100,[(0,⟨0,1,0⟩),(1,⟨0,0,4⟩),(2,⟨0,1,0⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3023 then ⟨⟨261700,295000⟩,1,25,[(0,⟨0,1,0⟩),(1,⟨1,-1,1⟩),(2,⟨0,1,0⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3024 then ⟨⟨261700,295000⟩,1,4000000000000000,[(3,⟨1,0,0⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3025 then ⟨⟨261700,295000⟩,1,4000000000000000,[(3,⟨0,1,0⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3026 then ⟨⟨261700,295000⟩,1,4000000000000000,[(3,⟨0,0,1⟩)]⟩ else
  if s.support.key="West" ∧ x.ident=3079 then ⟨⟨261700,295000⟩,1,4000000000000000,[(4,⟨1,0,0⟩),(5,⟨0,1,0⟩),(6,⟨0,0,1⟩)]⟩ else
  if s.support.key="UpperA" ∧ x.ident=1777 then ⟨⟨295000,315260⟩,1,20,[(0,⟨1,1,1⟩)]⟩ else
  if s.support.key="UpperB" ∧ x.ident=1453 then ⟨⟨295000,319700⟩,1,100,[(0,⟨1,1,1⟩)]⟩ else
  if s.support.key="UpperA" ∧ x.ident=1778 then ⟨⟨295000,315260⟩,1,10,[(1,⟨1,1,1⟩)]⟩ else
  if s.support.key="UpperB" ∧ x.ident=1454 then ⟨⟨295000,319700⟩,1,50,[(1,⟨1,1,1⟩)]⟩ else
  if s.support.key="UpperA" ∧ x.ident=1779 then ⟨⟨295000,315260⟩,1,20,[(2,⟨1,1,1⟩)]⟩ else
  if s.support.key="UpperB" ∧ x.ident=1455 then ⟨⟨295000,319700⟩,1,100,[(2,⟨1,1,1⟩)]⟩ else
  ⟨⟨295000,314214⟩,1,8000000000000000,[(7,⟨38942,19728,514⟩),(8,⟨0,19214,38428⟩)]⟩
end
end L128.Bound23.Price.Projection

