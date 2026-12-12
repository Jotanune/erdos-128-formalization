import Even.PermReader
namespace L128.Bound23.Even
open Host
set_option maxHeartbeats 3200000
set_option maxRecDepth 262144

def perms : List Nat := (permsData% "data/even/perms.bin").flatMap (unpack 252)

theorem perms_ok : complete 8 perms = true := by native_decide

theorem perms_equiv : ∃ e : Fin perms.length ≃ Equiv.Perm (Fin 8),
    ∀ i k, (e i k).val = atPos (perms.get i) k.val :=
  bijection perms_ok

end L128.Bound23.Even
#print axioms L128.Bound23.Even.perms_equiv
