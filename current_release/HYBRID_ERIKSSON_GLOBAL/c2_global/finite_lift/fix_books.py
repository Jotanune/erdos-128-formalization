from pathlib import Path
p=Path(__file__).with_name("HCBooks.lean")
s=p.read_text(encoding="utf-8").replace("  | cons a t ih => simp [maskFrom,Nat.testBit_or,Nat.testBit_two_pow,ih,Fin.ext_iff,eq_comm]","""  | cons a t ih =>
    simp only [maskFrom,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,List.mem_cons,ih]
    constructor
    · rintro (h|h)
      · left; apply Fin.ext; omega
      · exact Or.inr h
    · rintro (h|h)
      · subst r; exact Or.inl (by simp)
      · exact Or.inr h""").replace("  change (symMasks.getD k.val 0).testBit ((r.val%720)) = decide (⟨r.val%720,_⟩ ∈ own k.val)\n  rw [stored_masks,Nat.mod_eq_of_lt r.isLt]","""  let x : Fin 720 := ⟨r.val%720,Nat.mod_lt _ (by decide)⟩
  have ex : x=r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  change (symMasks.getD k.val 0).testBit x.val = decide (x ∈ own k.val)
  rw [ex,stored_masks]""")
p.write_text(s,encoding="utf-8")

