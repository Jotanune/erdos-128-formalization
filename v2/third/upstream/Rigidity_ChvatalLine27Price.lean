import Rigidity_ChvatalLine27Frame
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Line27
noncomputable section

theorem offered_cost (t : ℝ) : energy Mx (hand t)=1/64-(t-1/24)^2 := by
  let f:=hand t
  have r0:=rows f (0 : Fin 16)
  change row Mx f 0=(f 6+(f 7+(f 8+(f 9+(f 10+f 11))))) at r0
  have r1:=rows f (1 : Fin 16)
  change row Mx f 1=(f 6+(f 7+(f 8+(f 9+(f 10+f 12))))) at r1
  have r2:=rows f (2 : Fin 16)
  change row Mx f 2=(f 6+(f 7+(f 8+(f 11+f 13)))) at r2
  have r3:=rows f (3 : Fin 16)
  change row Mx f 3=(f 6+(f 7+(f 10+(f 12+f 14)))) at r3
  have r4:=rows f (4 : Fin 16)
  change row Mx f 4=(f 6+(f 7+(f 13+f 14))) at r4
  have r5:=rows f (5 : Fin 16)
  change row Mx f 5=(f 6+(f 8+(f 11+(f 13+f 15)))) at r5
  have r6:=rows f (6 : Fin 16)
  change row Mx f 6=(f 0+(f 1+(f 2+(f 3+(f 4+f 5))))) at r6
  have r7:=rows f (7 : Fin 16)
  change row Mx f 7=(f 0+(f 1+(f 2+(f 3+(f 4+f 15))))) at r7
  have r8:=rows f (8 : Fin 16)
  change row Mx f 8=(f 0+(f 1+(f 2+(f 5+f 14)))) at r8
  have r9:=rows f (9 : Fin 16)
  change row Mx f 9=(f 0+(f 1+(f 13+f 14))) at r9
  have r10:=rows f (10 : Fin 16)
  change row Mx f 10=(f 0+(f 1+(f 3+(f 13+f 15)))) at r10
  have r11:=rows f (11 : Fin 16)
  change row Mx f 11=(f 0+(f 2+(f 5+(f 12+f 14)))) at r11
  have r12:=rows f (12 : Fin 16)
  change row Mx f 12=(f 1+(f 3+(f 11+(f 13+f 15)))) at r12
  have r13:=rows f (13 : Fin 16)
  change row Mx f 13=(f 2+(f 4+(f 5+(f 9+(f 10+f 12))))) at r13
  have r14:=rows f (14 : Fin 16)
  change row Mx f 14=(f 3+(f 4+(f 8+(f 9+(f 11+f 15))))) at r14
  have r15:=rows f (15 : Fin 16)
  change row Mx f 15=(f 5+(f 7+(f 10+(f 12+f 14)))) at r15
  change (∑ i,f i*row Mx f i)/2=_
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  change ((f 0*row Mx f 0)+((f 1*row Mx f 1)+((f 2*row Mx f 2)+((f 3*row Mx f 3)+((f 4*row Mx f 4)+((f 5*row Mx f 5)+((f 6*row Mx f 6)+((f 7*row Mx f 7)+((f 8*row Mx f 8)+((f 9*row Mx f 9)+((f 10*row Mx f 10)+((f 11*row Mx f 11)+((f 12*row Mx f 12)+((f 13*row Mx f 13)+((f 14*row Mx f 14)+(f 15*row Mx f 15))))))))))))))))/2=_
  rw [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15]
  change (((1/12-t/2)*(0+(0+(0+(0+((t)+0))))))+(((1/12-t/2)*(0+(0+(0+(0+((t)+(1/12-t/2)))))))+(((t)*(0+(0+(0+(0+0)))))+((0*(0+(0+((t)+((1/12-t/2)+(1/12+t/2))))))+(((1/12-t/2)*(0+(0+(0+(1/12+t/2)))))+(((1/12-t/2)*(0+(0+(0+(0+0)))))+((0*((1/12-t/2)+((1/12-t/2)+((t)+(0+((1/12-t/2)+(1/12-t/2)))))))+((0*((1/12-t/2)+((1/12-t/2)+((t)+(0+((1/12-t/2)+0))))))+((0*((1/12-t/2)+((1/12-t/2)+((t)+((1/12-t/2)+(1/12+t/2))))))+((0*((1/12-t/2)+((1/12-t/2)+(0+(1/12+t/2)))))+(((t)*((1/12-t/2)+((1/12-t/2)+(0+(0+0)))))+((0*((1/12-t/2)+((t)+((1/12-t/2)+((1/12-t/2)+(1/12+t/2))))))+(((1/12-t/2)*((1/12-t/2)+(0+(0+(0+0)))))+((0*((t)+((1/12-t/2)+((1/12-t/2)+(0+((t)+(1/12-t/2)))))))+(((1/12+t/2)*(0+((1/12-t/2)+(0+(0+(0+0))))))+(0*((1/12-t/2)+(0+((t)+((1/12-t/2)+(1/12+t/2)))))))))))))))))))))/2=1/64-(t-1/24)^2
  ring

end
end SparseHalfSuite.ChvatalModel.Supports.Line27
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line27.offered_cost
