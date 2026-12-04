import CataloguePassK0
import CataloguePassK1
import CataloguePassK2
import CataloguePassK3
import CataloguePassK4
import CataloguePassK5
import CataloguePassK6
import CataloguePassK7
import CataloguePassV8
import Prices243
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem covered1 : Covers 1 hosts1 :=
  induction_step empty_covered (fun i => ⟨programs0.getD i.val #[], tables0 i⟩)
theorem covered2 : Covers 2 hosts2 :=
  induction_step covered1 (fun i => ⟨programs1.getD i.val #[], tables1 i⟩)
theorem covered3 : Covers 3 hosts3 :=
  induction_step covered2 (fun i => ⟨programs2.getD i.val #[], tables2 i⟩)
theorem covered4 : Covers 4 hosts4 :=
  induction_step covered3 (fun i => ⟨programs3.getD i.val #[], tables3 i⟩)
theorem covered5 : Covers 5 hosts5 :=
  induction_step covered4 (fun i => ⟨programs4.getD i.val #[], tables4 i⟩)
theorem covered6 : Covers 6 hosts6 :=
  induction_step covered5 (fun i => ⟨programs5.getD i.val #[], tables5 i⟩)
theorem covered7 : Covers 7 hosts7 :=
  induction_step covered6 (fun i => ⟨programs6.getD i.val #[], tables6 i⟩)
theorem covered8 : Covers 8 hosts8 :=
  induction_step covered7 (fun i => ⟨programs7.getD i.val #[], tables7 i⟩)

def representative (i : Fin 410) : TFGraph Positions :=
  decode 8 (hosts8.getD i.val 0) (valid8 i)

theorem represents (g : TFGraph Positions) : Nonempty (CatalogueWitness representative g) := by
  obtain ⟨i,p,h⟩ := covered8 g
  exact ⟨⟨⟨i.val,i.isLt⟩,p,graph_ext h⟩⟩

noncomputable def witness (g : TFGraph Positions) : CatalogueWitness representative g :=
  Classical.choice (represents g)

theorem finite_certificate_243 {V : Type*} [Fintype V] (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (one : ∑ v, w v = 1) (g : TFGraph V)
    (row : TFGraph Positions → ℝ)
    (priced : ∀ h, orbit8 row (representative h) = C243.price h) :
    expectation Positions w (fun x => row (induced g x)) < 0 :=
  C243.finite_certificate w hw one g representative witness row priced

end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.represents
#print axioms HybridFiniteLift.Catalogue.finite_certificate_243
