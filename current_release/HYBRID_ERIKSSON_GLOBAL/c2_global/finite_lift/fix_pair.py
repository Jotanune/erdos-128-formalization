from pathlib import Path
p=Path(__file__).with_name("HCPair.lean")
s=p.read_text(encoding="utf-8").replace("  simp only [Finset.sum_mul,Finset.mul_sum]","  rw [Finset.sum_mul]\n  exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)",1)
lo=s.index("  simp only [point");en=s.index("\ntheorem singleton_expect",lo)
s=s[:lo]+"""  have ff (u : V → ℝ) : (∑ i, ∑ j, u i*(A i j*u j)) = form A u u := by
    simp only [form,row,Finset.mul_sum]
  simp only [point,div_eq_mul_inv,Finset.sum_add_distrib,←Finset.sum_mul]
  rw [product_sums w w,product_sums s s,ff w,ff s,norm]
  change _ = (form A w w+form A s s)*_+_+c₂*(∑ i,s i)^2
  ring
"""+s[en:]
s=s.replace("  simp only [Sum.elim_inl,Sum.elim_inr,singleton_expect,Finset.mul_sum,mul_assoc]","  simp only [Sum.elim_inl,Sum.elim_inr,singleton_expect]\n  rw [singleton_expect w (fun u => ∑ v,w v*f u v)]\n  simp only [Finset.mul_sum,mul_assoc]")
p.write_text(s,encoding="utf-8")

