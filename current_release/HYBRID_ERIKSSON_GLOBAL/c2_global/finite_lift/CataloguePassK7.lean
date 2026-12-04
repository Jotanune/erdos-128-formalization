import CheckK7B0N2
import CheckK7B2N2
import CheckK7B4N2
import CheckK7B6N4
import CheckK7B10N4
import CheckK7B14N4
import CheckK7B18N4
import CheckK7B22N4
import CheckK7B26N4
import CheckK7B30N4
import CheckK7B34N4
import CheckK7B38N4
import CheckK7B42N4
import CheckK7B46N4
import CheckK7B50N4
import CheckK7B54N4
import CheckK7B58N4
import CheckK7B62N4
import CheckK7B66N4
import CheckK7B70N4
import CheckK7B74N4
import CheckK7B78N4
import CheckK7B82N4
import CheckK7B86N4
import CheckK7B90N4
import CheckK7B94N4
import CheckK7B98N4
import CheckK7B102N4
import CheckK7B106N1
import CoverageGlue
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem mergeK7_2_4 : ∀ j : Fin 4, bankOK 7 (hosts7.getD (2+j.val) 0) hosts8 (programs7.getD (2+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 2 2 2 okCheckK7B2N2 okCheckK7B4N2
private theorem mergeK7_0_6 : ∀ j : Fin 6, bankOK 7 (hosts7.getD (0+j.val) 0) hosts8 (programs7.getD (0+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 0 2 4 okCheckK7B0N2 mergeK7_2_4
private theorem mergeK7_6_8 : ∀ j : Fin 8, bankOK 7 (hosts7.getD (6+j.val) 0) hosts8 (programs7.getD (6+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 6 4 4 okCheckK7B6N4 okCheckK7B10N4
private theorem mergeK7_14_8 : ∀ j : Fin 8, bankOK 7 (hosts7.getD (14+j.val) 0) hosts8 (programs7.getD (14+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 14 4 4 okCheckK7B14N4 okCheckK7B18N4
private theorem mergeK7_6_16 : ∀ j : Fin 16, bankOK 7 (hosts7.getD (6+j.val) 0) hosts8 (programs7.getD (6+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 6 8 8 mergeK7_6_8 mergeK7_14_8
private theorem mergeK7_0_22 : ∀ j : Fin 22, bankOK 7 (hosts7.getD (0+j.val) 0) hosts8 (programs7.getD (0+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 0 6 16 mergeK7_0_6 mergeK7_6_16
private theorem mergeK7_26_8 : ∀ j : Fin 8, bankOK 7 (hosts7.getD (26+j.val) 0) hosts8 (programs7.getD (26+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 26 4 4 okCheckK7B26N4 okCheckK7B30N4
private theorem mergeK7_22_12 : ∀ j : Fin 12, bankOK 7 (hosts7.getD (22+j.val) 0) hosts8 (programs7.getD (22+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 22 4 8 okCheckK7B22N4 mergeK7_26_8
private theorem mergeK7_34_8 : ∀ j : Fin 8, bankOK 7 (hosts7.getD (34+j.val) 0) hosts8 (programs7.getD (34+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 34 4 4 okCheckK7B34N4 okCheckK7B38N4
private theorem mergeK7_42_8 : ∀ j : Fin 8, bankOK 7 (hosts7.getD (42+j.val) 0) hosts8 (programs7.getD (42+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 42 4 4 okCheckK7B42N4 okCheckK7B46N4
private theorem mergeK7_34_16 : ∀ j : Fin 16, bankOK 7 (hosts7.getD (34+j.val) 0) hosts8 (programs7.getD (34+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 34 8 8 mergeK7_34_8 mergeK7_42_8
private theorem mergeK7_22_28 : ∀ j : Fin 28, bankOK 7 (hosts7.getD (22+j.val) 0) hosts8 (programs7.getD (22+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 22 12 16 mergeK7_22_12 mergeK7_34_16
private theorem mergeK7_0_50 : ∀ j : Fin 50, bankOK 7 (hosts7.getD (0+j.val) 0) hosts8 (programs7.getD (0+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 0 22 28 mergeK7_0_22 mergeK7_22_28
private theorem mergeK7_54_8 : ∀ j : Fin 8, bankOK 7 (hosts7.getD (54+j.val) 0) hosts8 (programs7.getD (54+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 54 4 4 okCheckK7B54N4 okCheckK7B58N4
private theorem mergeK7_50_12 : ∀ j : Fin 12, bankOK 7 (hosts7.getD (50+j.val) 0) hosts8 (programs7.getD (50+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 50 4 8 okCheckK7B50N4 mergeK7_54_8
private theorem mergeK7_62_8 : ∀ j : Fin 8, bankOK 7 (hosts7.getD (62+j.val) 0) hosts8 (programs7.getD (62+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 62 4 4 okCheckK7B62N4 okCheckK7B66N4
private theorem mergeK7_70_8 : ∀ j : Fin 8, bankOK 7 (hosts7.getD (70+j.val) 0) hosts8 (programs7.getD (70+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 70 4 4 okCheckK7B70N4 okCheckK7B74N4
private theorem mergeK7_62_16 : ∀ j : Fin 16, bankOK 7 (hosts7.getD (62+j.val) 0) hosts8 (programs7.getD (62+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 62 8 8 mergeK7_62_8 mergeK7_70_8
private theorem mergeK7_50_28 : ∀ j : Fin 28, bankOK 7 (hosts7.getD (50+j.val) 0) hosts8 (programs7.getD (50+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 50 12 16 mergeK7_50_12 mergeK7_62_16
private theorem mergeK7_78_8 : ∀ j : Fin 8, bankOK 7 (hosts7.getD (78+j.val) 0) hosts8 (programs7.getD (78+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 78 4 4 okCheckK7B78N4 okCheckK7B82N4
private theorem mergeK7_86_8 : ∀ j : Fin 8, bankOK 7 (hosts7.getD (86+j.val) 0) hosts8 (programs7.getD (86+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 86 4 4 okCheckK7B86N4 okCheckK7B90N4
private theorem mergeK7_78_16 : ∀ j : Fin 16, bankOK 7 (hosts7.getD (78+j.val) 0) hosts8 (programs7.getD (78+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 78 8 8 mergeK7_78_8 mergeK7_86_8
private theorem mergeK7_94_8 : ∀ j : Fin 8, bankOK 7 (hosts7.getD (94+j.val) 0) hosts8 (programs7.getD (94+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 94 4 4 okCheckK7B94N4 okCheckK7B98N4
private theorem mergeK7_102_5 : ∀ j : Fin 5, bankOK 7 (hosts7.getD (102+j.val) 0) hosts8 (programs7.getD (102+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 102 4 1 okCheckK7B102N4 okCheckK7B106N1
private theorem mergeK7_94_13 : ∀ j : Fin 13, bankOK 7 (hosts7.getD (94+j.val) 0) hosts8 (programs7.getD (94+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 94 8 5 mergeK7_94_8 mergeK7_102_5
private theorem mergeK7_78_29 : ∀ j : Fin 29, bankOK 7 (hosts7.getD (78+j.val) 0) hosts8 (programs7.getD (78+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 78 16 13 mergeK7_78_16 mergeK7_94_13
private theorem mergeK7_50_57 : ∀ j : Fin 57, bankOK 7 (hosts7.getD (50+j.val) 0) hosts8 (programs7.getD (50+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 50 28 29 mergeK7_50_28 mergeK7_78_29
private theorem mergeK7_0_107 : ∀ j : Fin 107, bankOK 7 (hosts7.getD (0+j.val) 0) hosts8 (programs7.getD (0+j.val) #[]) :=
  joinRange (P := fun i => bankOK 7 (hosts7.getD (i) 0) hosts8 (programs7.getD (i) #[])) 0 50 57 mergeK7_0_50 mergeK7_50_57
theorem tables7 (i : Fin 107) : bankOK 7 (hosts7.getD (i.val) 0) hosts8 (programs7.getD (i.val) #[]) := by
  simpa only [Nat.zero_add] using mergeK7_0_107 i
end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.tables7
