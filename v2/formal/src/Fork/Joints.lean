import Fork.Joints.JA00
import Fork.Joints.JA01
import Fork.Joints.JA02
import Fork.Joints.JA03
import Fork.Joints.JA04
import Fork.Joints.JA05
import Fork.Joints.JA06
import Fork.Joints.JA07
import Fork.Joints.JA08
import Fork.Joints.JA09
import Fork.Joints.JA10
import Fork.Joints.JA11
import Fork.Joints.JA12
import Fork.Joints.JA13
import Fork.Joints.JA14
import Fork.Joints.JA15
import Fork.Joints.JC02
import Fork.Joints.JD00
import Fork.Joints.JD01
import Fork.Joints.JD02
import Fork.Joints.JD03
import Fork.Joints.JD04
import Fork.Joints.JD05
import Fork.Joints.JE00
import Fork.Joints.JE01
import Fork.Joints.JE02
import Fork.Joints.JE03
import Fork.Joints.JE04
import Fork.Joints.JE05

namespace L128.Bound23.Price.Fork.Joints
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144

theorem completeA (bcl : Selection.Partitions.{u}) : Span.{u} Lower.slab lowerRows 342 390 :=
  (concat (by decide) (by decide) (concat (by decide) (by decide) (concat (by decide) (by decide) (concat (by decide) (by decide) (paidJA00 bcl) (paidJA01 bcl)) (concat (by decide) (by decide) (paidJA02 bcl) (paidJA03 bcl))) (concat (by decide) (by decide) (concat (by decide) (by decide) (paidJA04 bcl) (paidJA05 bcl)) (concat (by decide) (by decide) (paidJA06 bcl) (paidJA07 bcl)))) (concat (by decide) (by decide) (concat (by decide) (by decide) (concat (by decide) (by decide) (paidJA08 bcl) (paidJA09 bcl)) (concat (by decide) (by decide) (paidJA10 bcl) (paidJA11 bcl))) (concat (by decide) (by decide) (concat (by decide) (by decide) (paidJA12 bcl) (paidJA13 bcl)) (concat (by decide) (by decide) (paidJA14 bcl) (paidJA15 bcl)))))
#print axioms completeA

theorem completeC (bcl : Selection.Partitions.{u}) : Span.{u} Central.slab midRows 0 1 :=
  (paidJC02 bcl)
#print axioms completeC

theorem completeD (bcl : Selection.Partitions.{u}) : Span.{u} UpperA.slab upRows 0 12 :=
  (concat (by decide) (by decide) (concat (by decide) (by decide) (paidJD00 bcl) (concat (by decide) (by decide) (paidJD01 bcl) (paidJD02 bcl))) (concat (by decide) (by decide) (paidJD03 bcl) (concat (by decide) (by decide) (paidJD04 bcl) (paidJD05 bcl))))
#print axioms completeD

theorem completeE (bcl : Selection.Partitions.{u}) : Span.{u} UpperB.slab highRows 0 12 :=
  (concat (by decide) (by decide) (concat (by decide) (by decide) (paidJE00 bcl) (concat (by decide) (by decide) (paidJE01 bcl) (paidJE02 bcl))) (concat (by decide) (by decide) (paidJE03 bcl) (concat (by decide) (by decide) (paidJE04 bcl) (paidJE05 bcl))))
#print axioms completeE

end L128.Bound23.Price.Fork.Joints
