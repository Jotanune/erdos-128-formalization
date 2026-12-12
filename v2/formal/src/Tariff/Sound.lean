import Tariff.Opt0
import Tariff.Opt1
import Tariff.Opt2
import Tariff.Opt3
import Tariff.Opt4
import Tariff.Opt5

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u

theorem in_range {x : Tag} {s : ℤ} (h : x.inside s = true) :
    0 ≤ α x.rate s ∧ 0 ≤ δ x.rate s := by
  unfold Tag.inside at h
  have H := of_decide_eq_true h
  have lo : -(2:ℝ)≤(s:ℝ)*x.L := by exact_mod_cast H.1
  have hi : (s:ℝ)*x.L ≤ 2 := by exact_mod_cast H.2
  simp only [α,δ,Tag.rate]
  push_cast
  constructor <;> linarith only [lo,hi]

theorem check_side {x : Tag} {s : ℤ} (h : x.side s=true) :
    Claim x.rate s := by
  simp only [Tag.side,Bool.and_eq_true] at h
  obtain ⟨⟨hs,hp⟩,hq⟩:=h
  obtain ⟨ha,hb⟩:=in_range hs
  apply sufficient ha hb
  · intro t h0 h1
    obtain ⟨p,hp,hv⟩:=cover_sound hp t h0 h1
    simp only [Tag.small,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact Or.inl (opt0_sound _ _ _ hv)
    exact Or.inr (opt1_sound _ _ _ hv)
  · intro t h0 h1
    obtain ⟨p,hp,hv⟩:=cover_sound hq t h0 h1
    simp only [Tag.large,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact Or.inl (opt2_sound _ _ _ hv)
    · exact Or.inr (Or.inl (opt3_sound _ _ _ hv))
    · exact Or.inr (Or.inr (Or.inl (opt4_sound _ _ _ hv)))
    exact Or.inr (Or.inr (Or.inr (opt5_sound _ _ _ hv)))

theorem verified_valid {x : Tag} (h : x.verified=true) : Valid.{u} x.rate := by
  simp only [Tag.verified,Bool.and_eq_true] at h
  apply transfer
  · simpa only [Int.cast_one] using check_side h.1
  · simpa only [Int.cast_neg,Int.cast_one] using check_side h.2

end
end L128.Tariff
#check L128.Tariff.verified_valid
#print axioms L128.Tariff.verified_valid
