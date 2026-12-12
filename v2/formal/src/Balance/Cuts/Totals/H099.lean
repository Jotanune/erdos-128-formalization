import Balance.Cuts.Permute
namespace L128.Balance.Cuts
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem H099 : Covered 99 100 := certify (by decide +kernel)
end L128.Balance.Cuts
#print axioms L128.Balance.Cuts.H099
