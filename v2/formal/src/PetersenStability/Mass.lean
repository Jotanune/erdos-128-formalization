import PetersenStability.Contact

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def ind (s : Set V) (i : V) : ℝ := if i ∈ s then 1 else 0
def vol (Y : V → ℝ) (s : Set V) := av Y (ind s)

variable {s t : Set V} {f g : V → ℝ}

section
omit [Fintype V]
theorem ind_in {i : V} (h : i ∈ s) : ind s i=1 := if_pos h
theorem ind_out {i : V} (h : i ∉ s) : ind s i=0 := if_neg h
theorem ind_nn (s : Set V) (i : V) : 0≤ ind s i := by unfold ind;split_ifs <;> norm_num
theorem ind_le (s : Set V) (i : V) : ind s i≤1 := by unfold ind;split_ifs <;> norm_num
theorem ind_mono (h : s⊆t) (v : V) : ind s v≤ ind t v := by
  by_cases hv : v∈s
  · rw [ind_in hv,ind_in (h hv)]
  rw [ind_out hv]
  exact ind_nn _ _
theorem ind_neg (s : Set V) (i : V) : ind sᶜ i=1-ind s i := by
  by_cases h : i∈s <;> simp [ind,h]
theorem set_nn (h : ∀ i,0≤Y i) (s : Set V) (i : V) : 0≤restricted Y s i := by
  by_cases hi : i∈s <;> simp [restricted,hi,h i]
theorem set_le (h : ∀ i,0≤Y i) (s : Set V) (i : V) : restricted Y s i≤Y i := by
  by_cases hi : i∈s <;> simp [restricted,hi,h i]
end

theorem vol_eq (Y : V → ℝ) (s : Set V) : (∑ i,restricted Y s i)=vol Y s := by
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [ind,restricted,h]

theorem av_ind (Y f : V → ℝ) (s : Set V) :
    av (restricted Y s) f=av Y (fun i=>ind s i*f i) := by
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [ind,restricted,h]

theorem on_le (h : ∀ i,0≤Y i) (p : ∀ i ∈ s,f i≤g i) :
    av (restricted Y s) f ≤ av (restricted Y s) g := by
  rw [av_ind,av_ind]
  apply av_mono h
  intro i
  by_cases hi : i∈s
  · simpa only [ind_in hi,one_mul] using p i hi
  simp [ind_out hi]

theorem av_mask (h : ∀ i,0≤Y i) (s : Set V) (p : ∀ i,0≤f i) :
    av (restricted Y s) f≤av Y f :=
  sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (set_le h _ i) (p i)

theorem vol_nn (h : ∀ i,0≤Y i) (s : Set V) : 0≤vol Y s := av_nn h (ind_nn s)

theorem vol_mono (h : ∀ i,0≤Y i) (p : s⊆t) : vol Y s≤vol Y t :=
  av_mono h (ind_mono p)

theorem vol_neg (h : ∑ i,Y i=y) (s : Set V) : vol Y sᶜ=y-vol Y s := by
  unfold vol
  rw [funext (ind_neg s),av_sub,av_const h,mul_one]

theorem vol_exists (hp : 0<vol Y s) : ∃ i ∈ s,0<Y i := by
  rw [←vol_eq] at hp
  obtain ⟨i,hi⟩ := mass_pos hp
  by_cases h : i∈s
  · exact ⟨i,h,by simpa [restricted,h] using hi⟩
  simp [restricted,h] at hi

theorem av_sum {ι : Type*} (Y : V → ℝ) (U : Finset ι) (f : ι → V → ℝ) :
    av Y (fun v=>∑ i ∈ U,f i v)=∑ i ∈ U,av Y (f i) := by
  simp only [av,mul_sum]
  rw [sum_comm]

theorem av_pair (X Y : V → ℝ) (s t : Set V) :
    av X (fun u=>av Y (fun v=>ind s u*ind t v))=vol X s*vol Y t := by
  simp only [av_mul,av_scale,vol]

theorem av_box (X Y : V → ℝ) (f : V → V → ℝ) (s t : Set V) :
    av (restricted X s) (fun i=>av (restricted Y t) (f i))=
    av X (fun i=>av Y (fun j=>ind s i*ind t j*f i j)) := by
  simp only [av_ind,mul_assoc,av_mul]

end
end L128.PetersenStability
#print axioms L128.PetersenStability.vol_eq
#print axioms L128.PetersenStability.vol_exists
#print axioms L128.PetersenStability.av_pair
#print axioms L128.PetersenStability.av_box

