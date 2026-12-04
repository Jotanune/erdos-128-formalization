import CheckK6B0N5
import CheckK6B5N5
import CheckK6B10N5
import CheckK6B15N5
import CheckK6B20N5
import CheckK6B25N5
import CheckK6B30N5
import CheckK6B35N3
import CoverageGlue
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem mergeK6_0_10 : ∀ j : Fin 10, bankOK 6 (hosts6.getD (0+j.val) 0) hosts7 (programs6.getD (0+j.val) #[]) :=
  joinRange (P := fun i => bankOK 6 (hosts6.getD (i) 0) hosts7 (programs6.getD (i) #[])) 0 5 5 okCheckK6B0N5 okCheckK6B5N5
private theorem mergeK6_10_10 : ∀ j : Fin 10, bankOK 6 (hosts6.getD (10+j.val) 0) hosts7 (programs6.getD (10+j.val) #[]) :=
  joinRange (P := fun i => bankOK 6 (hosts6.getD (i) 0) hosts7 (programs6.getD (i) #[])) 10 5 5 okCheckK6B10N5 okCheckK6B15N5
private theorem mergeK6_0_20 : ∀ j : Fin 20, bankOK 6 (hosts6.getD (0+j.val) 0) hosts7 (programs6.getD (0+j.val) #[]) :=
  joinRange (P := fun i => bankOK 6 (hosts6.getD (i) 0) hosts7 (programs6.getD (i) #[])) 0 10 10 mergeK6_0_10 mergeK6_10_10
private theorem mergeK6_20_10 : ∀ j : Fin 10, bankOK 6 (hosts6.getD (20+j.val) 0) hosts7 (programs6.getD (20+j.val) #[]) :=
  joinRange (P := fun i => bankOK 6 (hosts6.getD (i) 0) hosts7 (programs6.getD (i) #[])) 20 5 5 okCheckK6B20N5 okCheckK6B25N5
private theorem mergeK6_30_8 : ∀ j : Fin 8, bankOK 6 (hosts6.getD (30+j.val) 0) hosts7 (programs6.getD (30+j.val) #[]) :=
  joinRange (P := fun i => bankOK 6 (hosts6.getD (i) 0) hosts7 (programs6.getD (i) #[])) 30 5 3 okCheckK6B30N5 okCheckK6B35N3
private theorem mergeK6_20_18 : ∀ j : Fin 18, bankOK 6 (hosts6.getD (20+j.val) 0) hosts7 (programs6.getD (20+j.val) #[]) :=
  joinRange (P := fun i => bankOK 6 (hosts6.getD (i) 0) hosts7 (programs6.getD (i) #[])) 20 10 8 mergeK6_20_10 mergeK6_30_8
private theorem mergeK6_0_38 : ∀ j : Fin 38, bankOK 6 (hosts6.getD (0+j.val) 0) hosts7 (programs6.getD (0+j.val) #[]) :=
  joinRange (P := fun i => bankOK 6 (hosts6.getD (i) 0) hosts7 (programs6.getD (i) #[])) 0 20 18 mergeK6_0_20 mergeK6_20_18
theorem tables6 (i : Fin 38) : bankOK 6 (hosts6.getD (i.val) 0) hosts7 (programs6.getD (i.val) #[]) := by
  simpa only [Nat.zero_add] using mergeK6_0_38 i
end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.tables6
