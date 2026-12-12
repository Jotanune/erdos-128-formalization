import Tariff.Polys

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u

def cover : ℕ → List Poly → Bool
  | 0, l => l.any Poly.good
  | n+1, l =>
    l.any Poly.good || (cover n (l.map Poly.left) && cover n (l.map Poly.right))

theorem certifies {l : List Poly} (h : l.any Poly.good=true) (t : ℝ)
    (ht : 0≤t) (hu : t≤1) : ∃ p ∈ l, 0≤p.val t := by
  obtain ⟨p,hp,hg⟩:=List.any_eq_true.mp h
  exact ⟨p,hp,Poly.good_val hg t ht hu⟩

theorem cover_sound {l : List Poly} {n : ℕ} (h : cover n l=true) (t : ℝ)
    (ht : 0≤t) (hu : t≤1) : ∃ p ∈ l, 0≤p.val t := by
  induction n generalizing l t with
  | zero => exact certifies h t ht hu
  | succ n ih =>
    rw [cover,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with hg | ⟨hs,hd⟩
    · exact certifies hg t ht hu
    rcases le_total (2*t) 1 with hm | hm
    · obtain ⟨q,hq,hv⟩:=ih hs (2*t) (by linarith) hm
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hq
      rw [Poly.val_left,show 2*t/2=t by ring] at hv
      exact ⟨p,hp,by linarith only [hv]⟩
    obtain ⟨q,hq,hv⟩:=ih hd (2*t-1) (by linarith) (by linarith)
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hq
    rw [Poly.val_right,show (2*t-1+1)/2=t by ring] at hv
    exact ⟨p,hp,by linarith only [hv]⟩

end
end L128.Tariff
#check L128.Tariff.cover_sound
#print axioms L128.Tariff.cover_sound
