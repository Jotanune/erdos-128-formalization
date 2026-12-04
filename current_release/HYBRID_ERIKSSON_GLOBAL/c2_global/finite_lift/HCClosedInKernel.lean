import HCSplitAccounts0
import HCSplitAccounts40
import HCSplitAccounts80
import HCSplitAccounts120
import HCSplitAccounts160
import HCSplitAccounts200
import HCSplitAccounts240
import HCSplitAccounts280
import HCSplitAccounts320
import HCSplitAccounts360
import HCSplitAccounts400
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
open R3Spectral SparseHalfSuite
theorem allAccounts : ∀ j : Fin 410,accountsOK j.val := by simpa only [Nat.zero_add] using (Catalogue.joinRange 0 40 370 split0 (Catalogue.joinRange 40 40 330 split40 (Catalogue.joinRange 80 40 290 split80 (Catalogue.joinRange 120 40 250 split120 (Catalogue.joinRange 160 40 210 split160 (Catalogue.joinRange 200 40 170 split200 (Catalogue.joinRange 240 40 130 split240 (Catalogue.joinRange 280 40 90 split280 (Catalogue.joinRange 320 40 50 split320 (Catalogue.joinRange 360 40 10 split360 split400))))))))))
theorem certifiedDollars (h : Fin 410) : hcLedger (Catalogue.representative h) = ((frozenHcLedger.getD h.val 0:Int):ℝ)/(C243.Parts.denom:ℝ) := by
  have S := (allAccounts h)
  unfold accountsOK at S
  simp only [Nat.mod_eq_of_lt h.isLt,Fin.eta] at S
  rw [←S.1]
  simp only [total14,Int.cast_add,Int.cast_mul,Int.cast_ofNat_Int,hcLedger,actual,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,weighted0,weighted1,weighted2,weighted3,weighted4,weighted5,weighted6,weighted7,weighted8,weighted9,weighted10,weighted11,weighted12,weighted13]
  ring
theorem exact_remainder (h : Fin 410) : hcLedger (Catalogue.representative h) + ((frozenOtherLedger.getD h.val 0:Int):ℝ)/(C243.Parts.denom:ℝ) = C243.Parts.remaining h := by
  have S := (allAccounts h)
  unfold accountsOK at S
  simp only [Nat.mod_eq_of_lt h.isLt,Fin.eta] at S
  rw [certifiedDollars,← add_div,C243.Parts.remaining]
  exact congrArg (fun z : ℝ => z/(C243.Parts.denom:ℝ)) (by exact_mod_cast S.2)
theorem remaining36_kernel {V : Type} [Fintype V] [DecidableEq V] (w : V → ℝ) (hw : capacities w) (G : TFGraph V) (bad : threshold ≤ beta (adj G) w) (density : energy (adj G) w ≤ cap/2) (others : TFGraph Positions → ℝ) (gram_prices : ∀ h, Grams.gramLedger (Catalogue.representative h) = C243.Parts.gram h) (other_prices : ∀ h,orbit8 others (Catalogue.representative h)=((frozenOtherLedger.getD h.val 0:Int):ℝ)/(C243.Parts.denom:ℝ)) : expectation Positions w (fun x => others (induced G x)) < 0 := by
  apply surviving36 w hw G bad density others gram_prices
  intro h
  rw [other_prices,exact_remainder]
end HybridFiniteLift.HC.Vertical

